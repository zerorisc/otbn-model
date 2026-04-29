Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import coqutil.Byte.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Properties.
Require Import coqutil.Map.Separation.
Require Import coqutil.Map.SeparationLogic.
Require Import coqutil.Semantics.OmniSmallstepCombinators.
Require Import coqutil.Tactics.Tactics.
Require Import coqutil.Word.Interface.
Require Import coqutil.Word.Properties.
Require Import coqutil.Z.PushPullMod.
Require Import Otbn.Semantics.Clobbers.
Require Import Otbn.ISA.ISA.
Require Import Otbn.Lib.Bignum.
Require Import Otbn.Lib.BignumProperties.
Require Import Otbn.Linker.Linker.
Require Import Otbn.Util.Map.
Require Import Otbn.Util.Loops.
Require Import Otbn.Semantics.Clobbers.
Require Import Otbn.Semantics.Semantics.
Require Import Otbn.Semantics.Properties.
Require Import Otbn.Semantics.Tactics.StraightlineStep.
Require Import Otbn.Util.Tactics.Mapsimpl.
Require Import Otbn.Util.Tactics.SubstLets.
Require Import Otbn.Util.Tactics.Zsimplify.
Import ListNotations.
Import ISA.Coercions.
Local Open Scope Z_scope.

(* TODO: move GCD proof to another file *)

From Coq Require Import Bool.
From Coq Require Import Lia.
From Coq Require Import ZArith.
From Coq Require Import Znumtheory.

(* re-import to refresh order *)
Require Import coqutil.Semantics.OmniSmallstepCombinators.

Local Open Scope Z_scope.

(* The following section is based on a proof contributed to
   fiat-crypto by David Benjamin:

   https://github.com/mit-plv/fiat-crypto/blob/7a356aa4ef6766fa672284d2cc1f54b89bac25fc/src/Arithmetic/BinaryExtendedGCD.v

   It has been modified to not rely on fiat-crypto's utility
 libraries, and to use the very similar binary words construction from
 coqutil instead of a version constructed from scratch (coqutil did
 not exist at the time of the original proof, if my memory serves).
 *)
(* TODO: copyright/license/whatever *)
Module BinaryExtendedGCD.
  Section BinaryExtendedGCD.  
    (** This section implements a constant-time version of the binary extended
        GCD algorithm, for computing modular inverses. It is the fully general
        version, supporting even moduli. In most cases, more specific algorithms
        should be used. For instance, inverting by a prime is simpler to do with
        Fermat's Little Theorem. However, RSA key generation requires the most
        general version.

        This algorithm is adapted from the Handbook of Applied Cryptography,
        section 14.4.3, algorithm 14.61. It was modified slightly to better
        bound coefficients, then recast into constant-time selects:

        1. Negate [B] and [C] so they are positive. The invariant now involves a
           subtraction.

        2. If step 2 (both [x] and [y] are even) runs, abort immediately. This
           algorithm only cares about [x] and [y] relatively prime.

        3. Subtract copies of [x] and [y] as needed in step 6 (both [u] and [v]
           are odd) so coefficients stay in bounds.

        4. Replace the [u >= v] check with [u > v]. This changes the end
           condition to [v = 0] rather than [u = 0]. This saves an extra
           subtraction due to which coefficients were negated.

        5. Rename x and y to a and n, to capture that one is a modulus.

        6. Rearrange steps 4 through 6 slightly. Merge the loops in steps 4 and
           5 into the main loop (step 7's goto), and move step 6 to the start of
           the loop iteration, ensuring each loop iteration halves at least one
           value.

        Note this algorithm does not handle either input being zero. *)

    (** Our algorithm is implemented over the following constant-time
        primitives. [add] and [sub] return a carry and borrow bit,
        respectively. *)
    Section GenericWordOps.
      Context {bits} {word : word.word bits}.

      Definition add (a b : word) : bool * word :=
        (2^bits <=? word.unsigned a + word.unsigned b, word.add a b).
      Definition sub (a b : word) : bool * word :=
        (word.unsigned a <? word.unsigned b, word.sub a b).
      Definition rshift1 (a : word) : word := word.sru a (word.of_Z 1).
      Definition select (t : bool) (a b : word) : word :=
        if t then a else b.
      Definition odd (a : word) : bool := Z.odd (word.unsigned a).
      Definition is_one (a : word) : bool := word.unsigned a =? 1.
 

      (** These helpers are implemented with temporaries. They return the final
          values of the temporaries, to model clobbering them in imperative
          code. *)
      Definition maybe_rshift1_carry
        (t carry : bool) (a : word) : word * word :=
        let tmp := rshift1 a in
        let a := select t tmp a in
        let a := if t && carry then word.add a (word.of_Z (2^(bits - 1)))
                 else a in
        (a, tmp).

      Definition maybe_rshift1 (t : bool) := maybe_rshift1_carry t false.

      Definition maybe_add (t : bool) (a b : word) : bool * word * word :=
        let (carry, tmp) := add a b in
        let a := select t tmp a in
        (carry && t, a, tmp).

      Lemma unsigned_rshift1 {ok:word.ok word} (a : word) :
        1 < bits ->
        word.unsigned (rshift1 a) = word.unsigned a / 2.
      Proof.
        cbv [rshift1]. intros. pose proof (word.unsigned_range a).
        rewrite word.unsigned_sru; rewrite word.unsigned_of_Z_1; [  | lia ].
        rewrite Z.shiftr_div_pow2, Z.pow_1_r by lia.
        apply Z.mod_small; split;
          [ apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound ]; lia.
      Qed.
    End GenericWordOps.

    (** We ultimately wish to compute [a] inverse mod [n]. Parameterize over
        both values' public widths. ([a]'s width may be smaller than [n]'s if it
        publicly-bounded. For instance, RSA key generation involves a public
        small [a], typically 65537, and a large secret modulus, the totient. *)
    Context {abits nbits : Z}.
    Context {worda : word abits} {worda_ok : word.ok worda} {abits_gt1 : 1 < abits}.
    Context {wordn : word nbits} {wordn_ok : word.ok wordn} {nbits_gt1 : 1 < nbits}.

    (** This is our loop state. *)
    Definition state : Type :=
      worda * wordn * (* a, n *)
      wordn * worda * wordn * worda * (* A, B, C, D *)
      wordn * wordn (* u, v *).

    Definition step (s : state) : state :=
      let '(a, n, A, B, C, D, u, v) := s in
      (* If both |u| and |v| are odd, subtract the smaller from the larger. *)
      let both_odd := odd u && odd v in
      let (v_less_than_u, tmp) := sub v u in
      let v := select (both_odd && negb v_less_than_u) tmp v in
      let (_, tmp) := sub u v in
      let u := select (both_odd && v_less_than_u) tmp u in

      (* If we updated one of the values, update the corresponding
         coefficient. *)
      let (carry, tmp) := add A C in
      let (borrow, tmp2) := sub tmp n in
      let borrow := borrow && negb carry in
      let tmp := select borrow tmp tmp2 in
      let A := select (both_odd && v_less_than_u) tmp A in
      let C := select (both_odd && negb v_less_than_u) tmp C in

      let (_, tmp) := add B D in
      let (_, tmp2) := sub tmp a in
      let tmp := select borrow tmp tmp2 in
      let B := select (both_odd && v_less_than_u) tmp B in
      let D := select (both_odd && negb v_less_than_u) tmp D in

      (* Our loop invariants hold at this point. Additionally, exactly one of
         [u] and [v] is now even. *)
      let u_even := negb (odd u) in
      let v_even := negb (odd v) in

      (* Halve the even one and adjust the corresponding coefficient. *)
      let (u, tmp) := maybe_rshift1 u_even u in
      let A_or_B_odd := odd A || odd B in
      let '(A_carry, A, tmp) := maybe_add (A_or_B_odd && u_even) A n in
      let '(B_carry, B, tmp) := maybe_add (A_or_B_odd && u_even) B a in
      let (A, tmp) := maybe_rshift1_carry u_even A_carry A in
      let (B, tmp) := maybe_rshift1_carry u_even B_carry B in

      let (v, tmp) := maybe_rshift1 v_even v in
      let C_or_D_odd := odd C || odd D in
      let '(C_carry, C, tmp) := maybe_add (C_or_D_odd && v_even) C n in
      let '(D_carry, D, tmp) := maybe_add (C_or_D_odd && v_even) D a in
      let (C, tmp) := maybe_rshift1_carry v_even C_carry C in
      let (D, tmp) := maybe_rshift1_carry v_even D_carry D in
      (a, n, A, B, C, D, u, v).

    Definition mod_inverse_consttime
               (a : worda) (n : wordn) : option (wordn) :=
      if negb (odd a) && negb (odd n)
      then None
      else
        let u := word.of_Z (word.unsigned a) in
        let v := n in
        let A := word.of_Z 1 in
        let B := word.of_Z 0 in
        let C := word.of_Z 0 in
        let D := word.of_Z 1 in
        let i := 0 in
        let '(a, n, A, B, C, D, u, v, _) :=
            (while (fun '(_, i) => i <? abits + nbits)
                   (fun '(s, i) => (step s, i + 1))
                   (Z.to_nat (abits + nbits))
                   (a, n, A, B, C, D, u, v, i)) in
        if is_one u
        then Some A
        else None.


    (** Proofs *)

    (** To simplify analysis, we split each loop in the middle, where the loop
        invariant also holds. *)

    Definition odd_step (s : state) : state :=
      let '(a, n, A, B, C, D, u, v) := s in

      (* If both |u| and |v| are odd, subtract the smaller from the larger. *)
      let both_odd := odd u && odd v in
      let (v_less_than_u, tmp) := sub v u in
      let v := select (both_odd && negb v_less_than_u) tmp v in
      let (_, tmp) := sub u v in
      let u := select (both_odd && v_less_than_u) tmp u in

      (* If we updated one of the values, update the corresponding
         coefficient. *)
      let (carry, tmp) := add A C in
      let (borrow, tmp2) := sub tmp n in
      let borrow := borrow && negb carry in
      let tmp := select borrow tmp tmp2 in
      let A := select (both_odd && v_less_than_u) tmp A in
      let C := select (both_odd && negb v_less_than_u) tmp C in

      let (_, tmp) := add B D in
      let (_, tmp2) := sub tmp a in
      let tmp := select borrow tmp tmp2 in
      let B := select (both_odd && v_less_than_u) tmp B in
      let D := select (both_odd && negb v_less_than_u) tmp D in
      (a, n, A, B, C, D, u, v).

    Definition even_step (s : state) : state :=
      let '(a, n, A, B, C, D, u, v) := s in

      (* This step should be called after [odd_step], which ensures at least one
         of [u] and [v] are even. *)
      let u_even := negb (odd u) in
      let v_even := negb (odd v) in

      (* Halve the even one and adjust the corresponding coefficient. *)
      let (u, tmp) := maybe_rshift1 u_even u in
      let A_or_B_odd := odd A || odd B in
      let '(A_carry, A, tmp) := maybe_add (A_or_B_odd && u_even) A n in
      let '(B_carry, B, tmp) := maybe_add (A_or_B_odd && u_even) B a in
      let (A, tmp) := maybe_rshift1_carry u_even A_carry A in
      let (B, tmp) := maybe_rshift1_carry u_even B_carry B in

      let (v, tmp) := maybe_rshift1 v_even v in
      let C_or_D_odd := odd C || odd D in
      let '(C_carry, C, tmp) := maybe_add (C_or_D_odd && v_even) C n in
      let '(D_carry, D, tmp) := maybe_add (C_or_D_odd && v_even) D a in
      let (C, tmp) := maybe_rshift1_carry v_even C_carry C in
      let (D, tmp) := maybe_rshift1_carry v_even D_carry D in
      (a, n, A, B, C, D, u, v).

    Ltac destruct_state s :=
      destruct s as [[[[[[[a n] A] B] C] D] u] v].

    Lemma step_even_odd (s : state) :
      even_step (odd_step s) = step s.
    Proof.
      destruct_state s. reflexivity. Qed.

    (** Next, we establish a core GCD invariant that the loop will maintain. *)
    Definition invariant (s : state) :=      
      match s with
      | (a, n, A, B, C, D, u, v) =>
          let a := word.unsigned a in
          let n := word.unsigned n in
          let A := word.unsigned A in
          let B := word.unsigned B in
          let C := word.unsigned C in
          let D := word.unsigned D in
          let u := word.unsigned u in
          let v := word.unsigned v in
        (* Bounds on all values. Note [B] and [D] have slightly looser bounds
           than [A] and [C]. *)
        a < n /\
        0 < u <= a /\
        0 <= v <= n /\
        0 <= A < n /\
        0 <= B <= a /\
        0 <= C < n /\
        0 <= D <= a /\
        (* The both even case is discarded early; [a] cannot have an inverse mod
           [n] if both are even. *)
        (Z.odd u = true \/ Z.odd v = true) /\
        (Z.odd a = true \/ Z.odd n = true) /\
        (* The extended GCD invariant. *)
        u = A*a - B*n /\
        v = D*n - C*a /\
        Z.gcd u v = Z.gcd a n
      end.

    Lemma if_func_distr (X Y : Type) (f : X -> Y) (t : bool) (a b : X) :
      (if t then f a else f b) = f (if t then a else b).
    Proof. destruct t; reflexivity. Qed.

    Ltac simplify_words :=
      cbv [select odd add sub maybe_add maybe_rshift1
                  maybe_rshift1_carry word.wrap is_one];
      try rewrite !if_func_distr.

    Ltac bool_to_prop_once :=
      first [rewrite andb_true_iff in * |
             rewrite andb_false_iff in * |
             rewrite orb_true_iff in * |
             rewrite orb_false_iff in * |
             rewrite negb_true_iff in * |
             rewrite negb_false_iff in * |
             rewrite Z.eqb_eq in * |
             rewrite Z.eqb_neq in * |
             rewrite Z.ltb_lt in * |
             rewrite Z.ltb_ge in * |
             rewrite Z.leb_le in * |
             rewrite Z.leb_gt in *].

    (** Consider all possible parities for [u] and [v], but discard the one where
        [u] and [v] are both even. *)
    Ltac destruct_odd_u_v u v :=
      destruct (Z.odd (word.unsigned u)) eqn:Hu;
      destruct (Z.odd (word.unsigned v)) eqn:Hv;
      [ | | |
        (* [u] and [v] cannot both be even by [invariant]. *)
        repeat lazymatch goal with
          | H : _ /\ _ |- _ => destruct H
          | H : _ \/ _ |- _ => destruct H
          end;
        match goal with
        | H : false = true |- _ => inversion H
        end ].

    (** This is a roundabout way of saying [n < A + C] that comes out of [add]
        and [sub] in [odd_step]. *)
    Lemma add_then_sub_gt (bits n A C : Z)
          (Hn : 0 <= n < 2^bits)
          (HA : 0 <= A < 2^bits)
          (HC : 0 <= C < 2^bits) :
      ((A + C) mod 2^bits <? n) && negb (2^bits <=? A + C) = (A + C <? n).
    Proof.
      destruct (A + C <? n) eqn:HACn;
        destruct (A + C <? 2^bits) eqn:HAC2bits;
        repeat first [bool_to_prop_once | split];
        repeat match goal with
               | H : ?a < ?m |- context[?a mod ?m] =>
                 rewrite (Z.mod_small a m) by lia
               | _ => lia
               end.
    Qed.

    (** Prove the left version of [Z.gcd_sub_diag_r]. *)
    Lemma Zgcd_sub_diag_l (n m : Z) : Z.gcd (n - m) m = Z.gcd n m.
    Proof.
      rewrite (Z.gcd_comm (n - m) m).
      rewrite (Z.gcd_comm n m).
      apply Z.gcd_sub_diag_r.
    Qed.

    Lemma odd_step_invariant
          (s : state)
          (H : invariant s) :
      invariant (odd_step s).
    Proof.
      destruct_state s.
      unfold odd_step, invariant in *.
      repeat lazymatch goal with H : _ /\ _ |- _ => destruct H end.
      pose proof word.unsigned_range a.
      pose proof word.unsigned_range n.
      pose proof word.unsigned_range A.
      pose proof word.unsigned_range B.
      pose proof word.unsigned_range C.
      pose proof word.unsigned_range D.
      pose proof word.unsigned_range u.
      pose proof word.unsigned_range v.
      simplify_words.

  
      repeat lazymatch goal with
             | |- context [word.unsigned (if _ then _ else _)] => rewrite word.unsigned_if
             | |- context [word.unsigned (word.add _ _)] => rewrite word.unsigned_add
             | |- context [word.unsigned (word.sub _ _)] => rewrite word.unsigned_sub
             end.
      cbv [word.wrap].

      rewrite add_then_sub_gt by lia.

      (* Expand all cases and simplify. While doing so, help [lia] with bounds
         on [B + D] to go with the [A + C] bounds. *)
      destruct (word.unsigned A + word.unsigned C <? word.unsigned n) eqn:HACn;
        [ assert (word.unsigned B + word.unsigned D <= word.unsigned a) by nia
        | assert (word.unsigned a <= word.unsigned B + word.unsigned D) by nia];
        destruct_odd_u_v u v;
        destruct (word.unsigned v <? word.unsigned u) eqn:Huv.
      all:cbn [andb negb].

        (* Discard the cases where [odd_step] is a no-op. [Hu] and [Hv] must be
           re-applied due to some simplification. *)
      all: repeat bool_to_prop_once.
      all:
        repeat match goal with
               | _ => rewrite Zminus_mod_idemp_l
               (* Note this relies both on [destruct] and [cbn] above clearing
                  all dead branches, as well as [Zminus_mod_idemp_l] above
                  simplifying some expressions. Some operations intentionally
                  overflow or underflow, but are either discarded by [select] or
                  cancelled out by a later operation. *)
               | _ => rewrite Z.mod_small
               | _ => split
               | _ => apply Z.mod_pos_bound
               | _ => rewrite Zgcd_sub_diag_l
               | _ => rewrite Z.gcd_sub_diag_r
               | _ => progress auto
               | _ => lia
               end.
    Qed.

    (** [even_step] writes [(x + y) / 2] slightly funny. *)
    Lemma add_carry_div2 (bits x y : Z)
          (Hbits : 0 < bits)
          (Hx : 0 <= x < 2^bits)
          (Hy : 0 <= y < 2^bits) :
      (if 2^bits <=? x + y
       then ((x + y) mod 2^bits / 2 + 2^(bits-1))
       else (x + y) mod 2^bits / 2) = (x + y) / 2.
    Proof.
      destruct (2^bits <=? x + y) eqn:Hxy; repeat bool_to_prop_once;
        [ | rewrite Z.mod_small by lia; lia ].
      (* 2^bits <= x + y *)
      rewrite Z.mod_eq by lia.
      assert (1 <= (x+y) / (2^bits) < 2)
        by (ssplit; [ apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound ]; lia).
      replace ((x+y) / 2^bits) with 1 by lia. rewrite Z.mul_1_r.
      rewrite <-(Z.add_opp_r (x + y)).
      replace (-2^bits) with ((-2^(bits-1))*2)
        by (rewrite Z.mul_opp_l, Z.mul_comm, <- Z.pow_succ_r; repeat (f_equal; try lia)).
      rewrite Z.div_add by lia.
      lia.
    Qed.

    Lemma gcd_div_rel_prime_l (a b c : Z)
          (Hc : 0 < c)
          (Hdiv : (c | a))
          (Hrel : rel_prime b c) :
      Z.gcd (a / c) b = Z.gcd a b.
    Proof.
      symmetry.
      apply Z.gcd_unique.
      - apply Z.gcd_nonneg.
      - apply (Z.divide_transitive (Z.gcd (a / c) b) (a / c) a).
        + apply Z.gcd_divide_l.
        + exists c; apply Zdivide_Zdiv_eq; trivial.
      - apply Z.gcd_divide_r.
      - intros q Hqa Hqb.
        destruct Hdiv as [x Hx].
        rewrite Hx in *.
        rewrite Z_div_mult by lia.
        apply Z.gcd_greatest;
          try apply (Gauss q c x);
          try apply (rel_prime_div b c q);
          try rewrite Z.mul_comm;
          trivial.
    Qed.

    Lemma gcd_div_rel_prime_r (a b c : Z)
          (Hc : 0 < c)
          (Hrel : rel_prime a c)
          (Hdiv : (c | b)) :
      Z.gcd a (b / c) = Z.gcd a b.
    Proof.
      rewrite (Z.gcd_comm a (b/c)).
      rewrite (Z.gcd_comm a b).
      apply gcd_div_rel_prime_l; trivial.
    Qed.

    (** Some easy lemmas bridging [Z.odd] with [Z.modulo], which
        [Z.div_mod_to_quot_rem] can handle. *)
    Lemma odd_mod_2 : forall z : Z,
        Z.odd z = true <-> z mod 2 = 1.
    Proof.
      intros z; split; intros H.
      - rewrite Zmod_odd; rewrite H; reflexivity.
      - rewrite Zmod_odd in H;
          destruct (Z.odd z); try trivial; lia.
    Qed.
    Lemma even_mod_2 : forall z : Z,
        Z.odd z = false <-> z mod 2 = 0.
    Proof.
      intros z; split; intros H.
      - rewrite Zmod_odd; rewrite H; reflexivity.
      - rewrite Zmod_odd in H;
          destruct (Z.odd z); try trivial; lia.
    Qed.

    Ltac fail_if_mod t m := match t with
                            | _ mod m => fail 1
                            | _ => idtac
                            end.

    Ltac push_mod_down_in t m :=
      match t with
      | context[(?x - ?y) mod m] =>
        first [fail_if_mod x m; rewrite (Zminus_mod_idemp_l x y m) in * |
               fail_if_mod y m; rewrite (Zminus_mod_idemp_r x y m) in *]
      | context[(?x + ?y) mod m] =>
        first [fail_if_mod x m; rewrite (Z.add_mod_idemp_l x y m) in * |
               fail_if_mod y m; rewrite (Z.add_mod_idemp_r x y m) in *]
      | context[(?x * ?y) mod m] =>
        first [fail_if_mod x m; rewrite (Z.mul_mod_idemp_l x y m) in * |
               fail_if_mod y m; rewrite (Z.mul_mod_idemp_r x y m) in *]
      end.

    Definition even_step1 u_even (u : wordn) :=
      let (u, tmp) := maybe_rshift1 u_even u in
      u.
    Definition even_step2 {bits1 bits2} {word1 : word.word bits1} {word2 : word.word bits2}
      u_even (n A : word1) (B : word2) :=
      let A_or_B_odd := odd A || odd B in
      let '(A_carry, A, tmp) := maybe_add (A_or_B_odd && u_even) A n in
      let (A, tmp) := maybe_rshift1_carry u_even A_carry A in
      A.

    Lemma even_step_eq a n A B C D u v :
      even_step (a, n, A, B, C, D, u, v)
      = let u_even := negb (odd u) in
        let u' := even_step1 u_even u in
        let A' := even_step2 u_even n A B in
        let B' := even_step2 u_even a B A in
        let v_even := negb (odd v) in
        let v' := even_step1 v_even v in
        let C' := even_step2 v_even n C D in
        let D' := even_step2 v_even a D C in
        (a, n, A', B', C', D', u', v').
    Proof.
      cbn.
      rewrite (orb_comm (odd B) (odd A)).
      rewrite (orb_comm (odd D) (odd C)).
      reflexivity.
    Qed.
    
    Lemma even_step1_eq u_even u :
      word.unsigned (even_step1 u_even u) = if u_even
                                            then word.unsigned u / 2
                                            else word.unsigned u.
    Proof.
      cbv [even_step1]. simplify_words.
      rewrite !word.unsigned_if, andb_false_r.
      rewrite unsigned_rshift1 by lia.
      destr u_even; try reflexivity.
    Qed.
      
    Lemma even_step2_eq {bits1 bits2} {word1 : word.word bits1} {word2 : word.word bits2}
      {word1_ok : word.ok word1} {word2_ok : word.ok word2}
      u_even n (A : word1) (B : word2) :
      1 < bits1 ->
      word.unsigned (even_step2 u_even n A B)
      = if u_even
        then if (Z.odd (word.unsigned A) || Z.odd (word.unsigned B))
             then (word.unsigned A + word.unsigned n) / 2
             else word.unsigned A / 2
        else word.unsigned A.
    Proof.
      intros; cbv [even_step2]. simplify_words.
      pose proof (word.unsigned_range n).
      pose proof (word.unsigned_range A).
      pose proof (word.unsigned_range B).
      assert (2*2^(bits1-1) = 2^bits1) by (rewrite <-Z.pow_succ_r by lia; f_equal; lia).
      assert (2^(bits1-1) < 2^bits1) by (apply Z.pow_lt_mono_r; lia).
      repeat match goal with
             | _ => rewrite word.unsigned_if
             | _ => rewrite word.unsigned_add
             | _ => rewrite unsigned_rshift1 by lia
             | _ => rewrite word.unsigned_of_Z
             end.
      destr u_even; cbn [negb andb];
        rewrite ?andb_false_r, ?andb_true_r; [ | reflexivity ].
      destr (Z.odd (word.unsigned A)); destr (Z.odd (word.unsigned B));
        cbn [negb andb orb]; rewrite ?andb_true_r, ?andb_false_r; [ .. | reflexivity ].
      all:etransitivity; [ | eapply add_carry_div2 with (bits:=bits1) ]; try lia.
      all:lazymatch goal with
          | |- context [if (?x <=? ?y) then _ else _] => destr (x <=? y); try reflexivity
          end.
      all:cbv [word.wrap]; rewrite (Z.mod_small (2^(bits1-1))) by lia.
      all:apply Z.mod_small.
      all:lazymatch goal with
          | |- context [((?x + ?y) mod 2 ^ ?bits) / 2] =>
              assert (0 <= ((x + y) mod 2 ^ bits) / 2 < 2^(bits-1))
              by (pose proof (Z.mod_pos_bound (x + y) (2^bits)) ltac:(lia);
                  split; [ apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound ]; lia)
          end.
      all:lia.
    Qed.

    Lemma odd_rel_prime_2 (x : Z) : Z.odd x = true -> rel_prime 2 x.
    Proof.
      rewrite odd_mod_2; intros.
      apply prime_rel_prime; [ apply prime_2 | ].
      rewrite <-Z.mod_divide; lia.
    Qed.

    Lemma even_divide_2 (x : Z) : Z.odd x = false -> (2 | x).
    Proof.
      rewrite even_mod_2; intros.
      rewrite <-Z.mod_divide; lia.
    Qed.

    Lemma even_step_add_div2 (u a n A B : Z) :
      0 <= u ->
      Z.odd a = true \/ Z.odd n = true ->
      Z.odd u = false ->
      u = A * a - B * n ->
      u / 2 = (if (Z.odd A || Z.odd B) then (A + n) / 2 else A / 2) * a
              - (if (Z.odd B || Z.odd A) then (B + a) / 2 else B / 2) * n.
    Proof.
      intros. subst u.
      rewrite Z.odd_sub, !Z.odd_mul in *.
      symmetry. apply Z.div_unique_exact; [ lia .. | ].
      ring_simplify. rewrite <-!(if_func_distr _ _ (Z.mul _)).
      do 4 lazymatch goal with
        | |- context [2 * ?x * (?y / 2)] =>
            replace (2 * x * (y / 2)) with ((y - y mod 2) * x) by (rewrite Z.mod_eq by lia; lia)
        end.
      rewrite !Zmod_odd, !Z.odd_add.
      destr (Z.odd A); destr (Z.odd B); destr (Z.odd a); destr (Z.odd n);
        cbn [orb andb xorb] in *; congruence || lia.
    Qed.

    Lemma even_step_invariant
          (s : state)
          (H : invariant s) :
      invariant (even_step s).
    Proof.
      destruct_state s.
      unfold invariant in *. cbv zeta.
      repeat lazymatch goal with
             | H : _ /\ _ |- _ => destruct H
             end.
      pose proof (word.unsigned_range a).
      pose proof (word.unsigned_range n).
      pose proof (word.unsigned_range A).
      pose proof (word.unsigned_range B).
      pose proof (word.unsigned_range C).
      pose proof (word.unsigned_range D).
      pose proof (word.unsigned_range u).
      pose proof (word.unsigned_range v).

      (* Helper lemma for the case when u is odd *)
      assert (if odd u then True else 0 < word.unsigned u / 2).
      { destruct (odd u) eqn:Hoddu; [ trivial | ].
        cbv [odd] in *.
        assert (word.unsigned u <> 1); [ | apply Z.div_str_pos; lia ].
        let H := fresh in intro H; rewrite H in Hoddu; cbn in Hoddu; congruence. }
      rewrite even_step_eq. cbv iota zeta.
      rewrite !even_step1_eq.
      rewrite !even_step2_eq by lia.
      change (Z.odd (word.unsigned u)) with (odd u) in *.
      change (Z.odd (word.unsigned v)) with (odd v) in *.

      (* destruct u, v parity cases -- both even is excluded by the invariant *)
      destr(odd u); destr (odd v); cbn [negb];
        [ | | | lazymatch goal with
                | H : false = true \/ false = true |- _ => destruct H; congruence
                end ];
        (* Keep only the relevant half of the problem in the context. *)
        match goal with
        | [ |- context[u]] => idtac
        | [ |- context[A]] => idtac
        | [ |- context[B]] => idtac
        | _ => clear dependent u; clear dependent A; clear dependent B
        end;
        match goal with
        | [ |- context[v]] => idtac
        | [ |- context[C]] => idtac
        | [ |- context[D]] => idtac
        | _ => clear dependent v; clear dependent C; clear dependent D
        end.

      (* split invariant cases *)
      all:ssplit.
      all:repeat lazymatch goal with
            | |- _ / _ <= _ => apply Z.div_le_upper_bound; lia
            | |- _ / _ < _ => apply Z.div_lt_upper_bound; lia
            | |- 0 <= _ / 2 => apply Z.div_pos; lia
            | |- 0 <= (if ?x then _ else _) => destr x
            | |- (if ?x then _ else _) < _ => destr x
            | |- (if ?x then _ else _) <= _ => destr x
            | H : context [ Z.odd (word.unsigned ?x) ] |- _ =>
                change (Z.odd (word.unsigned x)) with (odd x) in H
            | |- context [ Z.odd (word.unsigned ?x) ] =>
                change (Z.odd (word.unsigned x)) with (odd x)
            | |- _ / 2 = _ - _ => apply even_step_add_div2; assumption || tauto || lia
            | |- Z.gcd _ (_ / 2) = Z.gcd _ _ =>
                rewrite gcd_div_rel_prime_r;
                auto using rel_prime_sym, odd_rel_prime_2, even_divide_2; lia
            | |- Z.gcd (_ / 2) _ = Z.gcd _ _ =>
                rewrite gcd_div_rel_prime_l;
                auto using rel_prime_sym, odd_rel_prime_2, even_divide_2; lia
            | H : ?P |- _ \/ ?P => right; exact H
            | H : ?P |- ?P \/ _ => left; exact H
            | H : ?P |- ?P => exact H
            | _ => lia
            end.
    Qed.

    Lemma step_invariant
          (s : state)
          (H : invariant s) :
      invariant (step s).
    Proof.
      rewrite <- step_even_odd.
      apply even_step_invariant.
      apply odd_step_invariant.
      trivial.
    Qed.

    (** Next, we show that [step] causes [u * v] to decrease by two each step.
        That means that, after enough steps, the product must be zero. *)

    Definition u_v_prod (s : state) : Z :=
      match s with
      | (_, u, v) => word.unsigned u * word.unsigned v
      end.

    Lemma odd_step_non_increasing (s : state) (H : invariant s) :
      u_v_prod (odd_step s) <= u_v_prod s.
    Proof.
      destruct_state s.
      unfold odd_step, u_v_prod, invariant in *.
      simplify_words.
      pose proof word.unsigned_range u.
      pose proof word.unsigned_range v.
      destruct_odd_u_v u v;
        destr (word.unsigned v <? word.unsigned u);
        cbn [negb andb];
        repeat match goal with
          | _ => rewrite word.unsigned_sub; cbv [word.wrap]
          | _ => rewrite Z.mod_small
          | _ => nia
          end.
    Qed.

    Definition u_or_v_even (s : state) : Prop :=
      match s with
      | (_, u, v) =>
        odd u = false \/ odd v = false
      end.

    Lemma odd_step_u_or_v_even (s : state) (H : invariant s) :
      u_or_v_even (odd_step s).
    Proof.
      destruct_state s.
      unfold odd_step, invariant, u_or_v_even in *.
      simplify_words.

      pose proof word.unsigned_range u.
      pose proof word.unsigned_range v.

      (* Throw away unnecessary bits. *)
      repeat lazymatch goal with
             | H : _ /\ _ |- _ => destruct H
             end.
      clear dependent a; clear dependent n; clear dependent A;
        clear dependent B; clear dependent C; clear dependent D.

      rewrite <-!(if_func_distr _ _ word.unsigned).
      rewrite <-!(if_func_distr _ _ Z.odd).
      rewrite !word.unsigned_sub.
      destr (Z.odd (word.unsigned u)); destr (Z.odd (word.unsigned v));
        destr (word.unsigned v <? word.unsigned u); cbn [negb andb]; auto.
      all:cbv [word.wrap]; rewrite Z.mod_small by lia.
      all:rewrite Z.odd_sub.
      all:destr (Z.odd (word.unsigned u)); destr (Z.odd (word.unsigned v)).
      all:cbn [xorb]; auto.
    Qed.

    Lemma even_step_shrinks
          (s : state)
          (H : invariant s)
          (Heven : u_or_v_even s) :
      u_v_prod (even_step s) <= (u_v_prod s) / 2.
    Proof.
      destruct_state s.
      unfold even_step, u_v_prod, invariant, u_or_v_even, odd in *.
      simplify_words.
 
      repeat lazymatch goal with
             | H : _ /\ _ |- _ => destruct H
             | H : _ \/ _ |- _ => destruct H
             end.
      all:destr (Z.odd (word.unsigned u)); try congruence.
      all:destr (Z.odd (word.unsigned v)); try congruence.
      all:cbn [negb andb].
      all:rewrite unsigned_rshift1 by lia.
      all:try (rewrite (Z.mul_comm (_ / _)); rewrite (Z.mul_comm (word.unsigned u))).
      all:apply Z.div_mul_le; lia.
    Qed.

    Lemma step_shrinks (s : state) (H : invariant s) :
      u_v_prod (step s) <= (u_v_prod s) / 2.
    Proof.
      repeat first [ rewrite <- step_even_odd
                   | rewrite even_step_shrinks
                   | apply Z.div_le_mono
                   | apply odd_step_non_increasing
                   | apply odd_step_invariant
                   | apply odd_step_u_or_v_even
                   | solve [trivial | lia]].
    Qed.

    (** Help the main proof learn that [step] leaves [a] and [n] unchanged. *)
    Definition state_get_a (s : state) :=
      match s with
      | (a, _, _, _, _, _, _, _) => a
      end.
    Definition state_get_n (s : state) :=
      match s with
      | (_, n, _, _, _, _, _, _) => n
      end.

    Lemma step_preserve_a_n (s : state) :
      state_get_a (step s) = state_get_a s /\
      state_get_n (step s) = state_get_n s.
    Proof.
      destruct_state s.
      unfold step, state_get_a, state_get_n.
      simplify_words.
      auto.
    Qed.

    Lemma gcd_even_even (a b : Z)
          (Ha : Z.odd a = false)
          (Hb : Z.odd b = false) :
      Z.gcd a b <> 1.
    Proof.
      intros Hgcd.
      rewrite even_mod_2 in Ha.
      rewrite even_mod_2 in Hb.
      rewrite Z.mod_divide in Ha by lia.
      rewrite Z.mod_divide in Hb by lia.
      pose proof (Z.gcd_greatest a b 2 Ha Hb) as H.
      rewrite Hgcd in H.
      apply Z.divide_1_r in H.
      lia.
    Qed.

    (** Finally, our correctness result. If [mod_inverse_consttime] returns
        something, it must be a modular inverse. If it does not, the inverse did
        not exist.

        Note the proof doesn't hold for [a = 0] or [n = 0], which should be
        handled by the caller. *)
    Theorem mod_inverse_consttime_spec
            (a n : Z)
            (Ha : 0 < a < 2^abits)
            (Hn : 0 < n < 2^nbits)
            (Hreduced : a < n) :
      match mod_inverse_consttime (word.of_Z a) (word.of_Z n) with
      | Some ainv =>
        0 <= word.unsigned ainv < n /\
        (word.unsigned ainv * a) mod n = 1
      | None => Z.gcd a n <> 1
      end.
    Proof.
      (* Tidy up the loop. *)
      unfold mod_inverse_consttime.
      simplify_words. rewrite !word.unsigned_of_Z.
      cbv [word.wrap].
      rewrite !Z.mod_small by
        (repeat first [split | apply Z.pow_gt_1 | lia]).

      (* Discard the both even case. *)
      destruct (negb (Z.odd a) && negb (Z.odd n)) eqn:both_even;        
        repeat bool_to_prop_once;
        [ apply gcd_even_even; tauto | ].

      lazymatch goal with |- context [while ?t ?b ?l ?i] => pattern (while t b l i) end.
      remember ((fun '(_,i) => Z.to_nat (abits + nbits - i)) : state * Z -> nat) as measure.
      lazymatch goal with |- ?P (while ?t ?b ?l ?s) =>
                          replace l with (measure s)
      end.
      {
      eapply (while.by_invariant
                (fun '(s, i) =>
                   invariant s /\
                   u_v_prod s <= a * n / 2^i /\
                   0 <= i /\
                   state_get_a s = word.of_Z a /\
                   state_get_n s = word.of_Z n)); subst measure.
      { (* Invariant holds in the beginning. *)
        unfold invariant, u_v_prod.
        rewrite !word.unsigned_of_Z_0, !word.unsigned_of_Z_1, !word.unsigned_of_Z.
        cbv [word.wrap]. rewrite !Z.mod_small by lia.
        repeat split; try rewrite Z.div_1_r; try solve [trivial | lia]. }
      { intros [s i].
        intros [Hinv [Hprod [Hi [Hpreserve_a Hpreserve_n]]]].
        destruct (i <? abits + nbits) eqn:Hbranch; repeat bool_to_prop_once.
        { (* If the loop continued, the invariant is preserved. *)          
          repeat split.
          - apply step_invariant; trivial.
          - rewrite step_shrinks by trivial.
            rewrite Z.pow_add_r by lia.
            rewrite Z.pow_1_r.
            rewrite <- Z.div_div by (try apply Z.pow_nonzero; lia).
            apply Z.div_le_mono; lia.
          - lia.
          - rewrite <- Hpreserve_a; apply step_preserve_a_n.
          - rewrite <- Hpreserve_n; apply step_preserve_a_n.
          - lia. }
        { (* If the loop exited, the invariant implies the postcondition. *)
          destruct s as [[[[[[[a' n'] A] B] C] D] u] v].
          unfold invariant, state_get_a, state_get_n, u_v_prod in *.
          rewrite Hpreserve_a in *; rewrite Hpreserve_n in *.
          clear dependent a'; clear dependent n'.

          repeat lazymatch goal with H : _ /\ _ |- _ => destruct H end.
          clear dependent C; clear dependent D.

          (* First, show [u = Z.gcd a n], by way of [v = 0]. *)
          assert (Hzero : word.unsigned u * word.unsigned v = 0).
          {
            assert (a * n / 2^i = 0).
            { apply (Z.pow_le_mono_r 2) in Hbranch; try lia.
              rewrite Z.pow_add_r in Hbranch by lia.
              apply Z.div_small; nia. }
            nia. }
          apply Z.mul_eq_0 in Hzero.
          destruct Hzero as [Hu | Hv]; try lia.
          rewrite Hv in *; clear dependent v.
          rewrite Z.gcd_0_r_nonneg in * by lia.
          rewrite !word.unsigned_of_Z in *.
          cbv [word.wrap] in *; rewrite !Z.mod_small in * by lia.
          match goal with
          | H : word.unsigned u = Z.gcd a n |- _ => rewrite H in *; clear dependent u
          end.

          destruct (Z.gcd a n =? 1) eqn:Hgcd; repeat bool_to_prop_once.
          { (* There is a mod inverse *)
            rewrite Hgcd in *.
            split; try lia.
            rewrite <- (Z.mod_add (word.unsigned A*a) (-word.unsigned B) n) by lia.
            rewrite <- (Z.mod_1_l n) by lia.
            f_equal; nia. }
          { (* No mod inverse *) trivial. } } } }
      { (* fuel <= measure *)
        subst; lia. }
    Qed.

  End BinaryExtendedGCD.
End BinaryExtendedGCD.


Section Defs.
  Import ISA.Notations.

  Definition modinv_labels_and_insns : list (string * insn (label:=string)) :=
      ([
            (* Zero the intermediate buffers.
             dmem[dptr_A..dptr_A+(plen*32)] <= 0
             dmem[dptr_B..dptr_B+(plen*32)] <= 0
             dmem[dptr_C..dptr_C+(plen*32)] <= 0
             dmem[dptr_D..dptr_D+(plen*32)] <= 0 *)
            "" -: li       x2, 31
          ; "" -: addi     x3, x13, 0
          ; "" -: addi     x4, x14, 0
          ; "" -: addi     x5, x15, 0
          ; "" -: addi     x6, x16, 0
          ; "" -: loop     x30
          ; "" -: bn.sid   x2, 0(x3++)
          ; "" -: bn.sid   x2, 0(x4++)
          ; "" -: bn.sid   x2, 0(x5++)
          ; "" -: loopend (bn.sid   x2, 0(x6++))

          (* Set the lowest limb of A to 1.
             dmem[dptr_A] <= 1 *)
          ; "" -: bn.addi  w20, w31, 1, FG0
          ; "" -: bn.sid   x20, 0(x13)
          (* Set the lowest limb of D to 1.
             dmem[dptr_D] <= 1 *)
          ; "" -: bn.addi  w20, w31, 1, FG0
          ; "" -: bn.sid   x20, 0(x16)
          (* Copy the argument to the buffer for u.
             dmem[dptr_u..dptr_u+(plen*32)] <= a *)
          ; "" -: addi     x3, x11, 0
          ; "" -: addi     x4, x17, 0
          ; "" -: loop     x30
          ; "" -: bn.lid   x20, 0(x3++)
          ; "" -: loopend (bn.sid   x20, 0(x4++))
          (* Copy the modulus to the buffer for v.
             dmem[dptr_v..dptr_v+(plen*32)] <= m *)
          ; "" -: addi     x3, x12, 0
          ; "" -: addi     x4, x18, 0
          ; "" -: loop     x30
          ; "" -: bn.lid   x20, 0(x3++)
          ; "" -: loopend (bn.sid   x20, 0(x4++))
          (* Calculate number of loop iterations = bitlen(m) + bitlen(a).
             x31 <= (x30 << 8) + (x30 << 8) = (x30 << 9) = 512*n *)
          ; "" -: slli     x31, x30, 9
          (* Main loop. *)
          ; "" -: loop     x31
          (* Load the least significant limb of u.
             w20 <= dmem[dptr_u] = u[255:0] *)
          ; "" -: bn.lid   x20, 0(x17)
          (* Load the least significant limb of v.
             w21 <= dmem[dptr_v] = v[255:0] *)
          ; "" -: bn.lid   x21, 0(x18)

          (* Construct a flag that is 1 if both u and v are odd.
             FG1.L <= (w20 & w21)[0] = u[0] && v[0] *)
          ; "" -: bn.and   w22, w21, w20, FG1

          (* Compare u and v.
             FG0.C <= v < u *)
          ; "" -: addi       x2, x17, 0
          ; "" -: addi       x3, x18, 0
          ; "" -: loop       x30
          (* w20 <= u[i] *)
          ; "" -: bn.lid   x20, 0(x2++)
          (* w21 <= v[i] *)
          ; "" -: bn.lid   x21, 0(x3++)
          (* FG0.C <= v[i] <? u[i] + FG0.C *)
          ; "" -: loopend (bn.cmpb  w21, w20, FG0)

          (* Capture FG0.C in a mask.
             w23 <= FG0.C ? 2^256 - 1 : 0 *)
          ; "" -: bn.subb  w23, w31, w31, FG0

         (* Select a mask that is all 1s if we should subtract v from u.
            w24 <= FG1.L ? w23 : w31 = (u[0] && v[0] && v < u) ? 2^256 - 1 : 0 *)
          ; "" -: bn.sel   w24, w23, w31, FG1.L

         (* Select a mask that is all 1s if we should subtract u from v.
            w25 <= FG1.L ? !w23 : w31 = (u[0] && v[0] && u <= v) ? 2^256 - 1 : 0 *)
          ; "" -: bn.not   w23, w23, FG0
          ; "" -: bn.sel   w25, w23, w31, FG1.L

          (* Clear flags for group 0. *)
          ; "" -: bn.sub   w31, w31, w31, FG0

          (* Conditionally subtract v from u.
             dmem[dptr_u..dptr_u+(plen*32)] <= dmem[dptr_u] - (dmem[dptr_v] & w24) *)
          ; "" -: addi     x2, x17, 0
          ; "" -: addi     x3, x18, 0
          ; "" -: loop     x30
          (* w20 <= u[i] *)
          ; "" -: bn.lid   x20, 0(x2)
          (* w21 <= v[i] *)
          ; "" -: bn.lid   x21, 0(x3++)
          (* w21 <= v[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= u[i] - (v[i] & w24) - FG0.C *)
          ; "" -: bn.subb  w20, w20, w21, FG0
          (* u[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x2++))

          (* Conditionally subtract u from v.
             dmem[dptr_v..dptr_v+(plen*32)] <= dmem[dptr_v] - (dmem[dptr_u] & w25) *)
          ; "" -: addi     x2, x17, 0
          ; "" -: addi     x3, x18, 0
          ; "" -: loop     x30
          (* w20 <= u[i] *)
          ; "" -: bn.lid   x20, 0(x2++)
          (* w21 <= v[i] *)
          ; "" -: bn.lid   x21, 0(x3)
          (* w20 <= u[i] & w25 *)
          ; "" -: bn.and   w20, w20, w25, FG0
          (* w21, FG0.C <= v[i] - (u[i] & w25) - FG0.C *)
          ; "" -: bn.subb  w21, w21, w20, FG0
          (* u[i] <= w21 *)
          ; "" -: bn.sid   x21, 0(x3++)

          (* Clear flags for both groups. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          ; "" -: bn.sub   w31, w31, w31, FG1

          (* Compare (A + C) to m.
             FG1.C <= A + C < m *)
          ; "" -: addi     x2, x12, 0
          ; "" -: addi     x3, x13, 0
          ; "" -: addi     x4, x15, 0
          ; "" -: loop     x30
          (* w20 <= A[i] *)
          ; "" -: bn.lid   x20, 0(x3++)
          (* w21 <= C[i] *)
          ; "" -: bn.lid   x21, 0(x4++)
          (* w23, FG0.C <= A[i] + C[i] + FG0.C *)
          ; "" -: bn.addc  w23, w20, w21, FG0
          (* w20 <= m[i] *)
          ; "" -: bn.lid   x20, 0(x2++)
          (* FG1.C <= w23 <? m[i] + FG1.C *)
          ; "" -: loopend (bn.cmpb  w23, w20, FG1)

          (* Capture ~FG0.C & FG1.C as a mask that is all 1s if we should subtract
             the modulus.
             w26 <= (~FG0.C & FG1.C) ? 0 : 2^256 - 1 *)
          ; "" -: bn.subb  w23, w31, w31, FG0
          ; "" -: bn.subb  w26, w31, w31, FG1
          ; "" -: bn.not   w26, w26, FG0
          ; "" -: bn.or    w26, w23, w26, FG0

          (* Clear flags for both groups. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          ; "" -: bn.sub   w31, w31, w31, FG1

          (* Update A if we updated u in the previous steps (w24 == 2^256-1). We
             additionally subtract the modulus if *both* w24,w26 == 2^256-1.
             dmem[dptr_A..dptr_A+(plen*32)] <= (w24 == 2^256-1) ? (A + C) mod m : A *)
          ; "" -: addi     x2, x12, 0
          ; "" -: addi     x3, x13, 0
          ; "" -: addi     x4, x15, 0
          ; "" -: loop     x30
          (* w20 <= A[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= C[i] *)
          ; "" -: bn.lid   x21, 0(x4++)
          (* w21 <= C[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= w20 + w21 + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* w21 <= m[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= m[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w21 <= m[i] & w24 & w26 *)
          ; "" -: bn.and   w21, w21, w26, FG0
          (* w20, FG1.C <= w20 - w21 - FG1.C  *)
          ; "" -: bn.subb  w20, w20, w21, FG1
          (* A[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))

          (* Update C if we updated v in the previous steps (w25 == 2^256-1). We
             additionally subtract the modulus if *both* w25,w26 == 2^256-1.
             dmem[dptr_C..dptr_C+(plen*32)] <= (w25 == 2^256-1) ? (A + C) mod m : C *)
          ; "" -: addi     x2, x12, 0
          ; "" -: addi     x3, x13, 0
          ; "" -: addi     x4, x15, 0
          ; "" -: loop     x30
          (* w20 <= C[i] *)
          ; "" -: bn.lid   x20, 0(x4)
          (* w21 <= A[i] *)
          ; "" -: bn.lid   x21, 0(x3++)
          (* w21 <= A[i] & w25 *)
          ; "" -: bn.and   w21, w21, w25, FG0
          (* w20, FG0.C <= w20 + w21 + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* w21 <= m[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= m[i] & w25 *)
          ; "" -: bn.and   w21, w21, w25, FG0
          (* w21 <= m[i] & w25 & w26 *)
          ; "" -: bn.and   w21, w21, w26, FG0
          (* w20, FG1.C <= w20 - w21 - FG1.C  *)
          ; "" -: bn.subb  w20, w20, w21, FG1
          (* C[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x4++))
          (* Clear flags for both groups. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          ; "" -: bn.sub   w31, w31, w31, FG1

          (* Compare (B + D) to a.
             FG1.C <= B + D < a *)
          ; "" -: addi     x2, x11, 0
          ; "" -: addi     x3, x14, 0
          ; "" -: addi     x4, x16, 0
          ; "" -: loop     x30
          (* w20 <= B[i] *)
          ; "" -: bn.lid   x20, 0(x3++)
          (* w21 <= D[i] *)
          ; "" -: bn.lid   x21, 0(x4++)
          (* w23, FG0.C <= B[i] + D[i] + FG0.C *)
          ; "" -: bn.addc  w23, w20, w21, FG0
          (* w20 <= a[i] *)
          ; "" -: bn.lid   x20, 0(x2++)
          (* FG1.C <= w23 <? m[i] + FG1.C *)
          ; "" -: loopend (bn.cmpb  w23, w20, FG1)

          (* Capture ~FG0.C & FG1.C as a mask that is all 1s if we should subtract
             the modulus.
               w26 <= (~FG0.C & FG1.C) ? 0 : 2^256 - 1 *)
          ; "" -: bn.subb  w23, w31, w31, FG0
          ; "" -: bn.subb  w26, w31, w31, FG1
          ; "" -: bn.not   w26, w26, FG0
          ; "" -: bn.or    w26, w23, w26, FG0
          
          (* Clear flags for both groups. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          ; "" -: bn.sub   w31, w31, w31, FG1
           
          (* Update B if we updated u in the previous steps (w24 == 2^256-1). We
             additionally subtract the modulus if *both* w24,w26 == 2^256-1.
               dmem[dptr_B..dptr_B+(plen*32)] <= (w24 == 2^256-1) ? (B + D) mod a : A *)
          ; "" -: addi     x2, x11, 0
          ; "" -: addi     x3, x14, 0
          ; "" -: addi     x4, x16, 0
          ; "" -: loop     x30
          (* w20 <= B[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= D[i] *)
          ; "" -: bn.lid   x21, 0(x4++)
          (* w21 <= D[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= w20 + w21 + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* w21 <= a[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= a[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w21 <= a[i] & w24 & w26 *)
          ; "" -: bn.and   w21, w21, w26, FG0
          (* w20, FG1.C <= w20 - w21 - FG1.C  *)
          ; "" -: bn.subb  w20, w20, w21, FG1
          (* B[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))
          
          (* Update D if we updated v in the previous steps (w25 == 2^256-1). We
             additionally subtract the modulus if *both* w25,w26 == 2^256-1.
               dmem[dptr_D..dptr_D+(plen*32)] <= (w25 == 2^256-1) ? (A + C) mod m : C *)
          ; "" -: addi     x2, x11, 0
          ; "" -: addi     x3, x14, 0
          ; "" -: addi     x4, x16, 0
          ; "" -: loop     x30
          (* w20 <= D[i] *)
          ; "" -: bn.lid   x20, 0(x4)
          (* w21 <= B[i] *)
          ; "" -: bn.lid   x21, 0(x3++)
          (* w21 <= B[i] & w25 *)
          ; "" -: bn.and   w21, w21, w25, FG0
          (* w20, FG0.C <= w20 + w21 + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* w21 <= a[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= a[i] & w25 *)
          ; "" -: bn.and   w21, w21, w25, FG0
          (* w21 <= a[i] & w25 & w26 *)
          ; "" -: bn.and   w21, w21, w26, FG0
          (* w20, FG1.C <= w20 - w21 - FG1.C  *)
          ; "" -: bn.subb  w20, w20, w21, FG1
          (* C[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x4++))
          
          (* Get a flag that is set if u is odd.
               FG1.L <= u[0] *)
          ; "" -: bn.lid   x20, 0(x17)
          ; "" -: bn.or    w20, w20, w31, FG1
          
          (* Shift u to the right 1 if FG1.L is unset.
               dmem[dptr_u..dptr_u+(plen*32)] <= FG1.L ? u : u >> 1 *)
          ; "" -: addi     x3, x17, 0
          ; "" -: bn.mov   w23, w31
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* Create an all-ones mask.
               w23 <= 2^256 - 1 *)
          ; "" -: bn.not   w24, w31, FG0
          
          (* Get a flag that is set if A or B is odd.
               FG0.L <= A[0] | B[0] *)
          ; "" -: bn.lid   x20, 0(x13)
          ; "" -: bn.lid   x21, 0(x14)
          ; "" -: bn.or    w20, w20, w21, FG0
          
          (* Select a mask for adding moduli to A and B (should do this if u is even
             and at least one of A and B is odd).
               w23 <= (!FG1.L && FG0.L) ? 2^256 - 1 : 0 *)
          ; "" -: bn.sel   w24, w31, w24, FG1.L
          ; "" -: bn.sel   w24, w24, w31, FG0.L
          
          (* Clear flags for group 0. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          
          (* Conditionally add m to A.
               dmem[dptr_A..dptr_A+(plen*32)] <= (!u[0] && (A[0] | B[0])) ? A + m : A *)
          ; "" -: addi     x2, x12, 0
          ; "" -: addi     x3, x13, 0
          ; "" -: loop     x30
          (* w20 <= A[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= m[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= m[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= A[i] + (m[i] & w23) + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* A[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))
          
          (* Capture the final carry bit in a register to use as the MSB for the
             shift. *)
          ; "" -: bn.addc  w23, w31, w31, FG0
          
          (* Shift A to the right 1 if FG1.L is unset.
               dmem[dptr_A..dptr_A+(plen*32)] <= FG1.L ? A : A >> 1 *)
          ; "" -: addi     x3, x13, 0
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* Clear flags for group 0. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          
          (* Conditionally add a to B.
               dmem[dptr_B..dptr_B+(plen*32)] <= (!u[0] && (A[0] | B[0])) ? B + a : B *)
          ; "" -: addi     x2, x11, 0
          ; "" -: addi     x3, x14, 0
          ; "" -: loop     x30
          (* w20 <= B[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= a[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= a[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= B[i] + (a[i] & w23) + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* B[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))
          
          (* Capture the final carry bit in a register to use as the MSB for the
             shift. *)
          ; "" -: bn.addc  w23, w31, w31, FG0
          
          (* Shift B to the right 1 if FG1.L is unset.
               dmem[dptr_B..dptr_B+(plen*32)] <= FG1.L ? B : B >> 1 *)
          ; "" -: addi     x3, x14, 0
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* Get a flag that is set if v is odd.
               FG1.L <= v[0] *)
          ; "" -: bn.lid   x20, 0(x18)
          ; "" -: bn.or    w20, w20, w31, FG1
          
          (* Shift v to the right 1 if FG1.L is unset.
               dmem[dptr_v..dptr_v+(plen*32)] <= FG1.L ? v : v >> 1 *)
          ; "" -: addi     x3, x18, 0
          ; "" -: bn.mov   w23, w31
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* Create an all-ones mask.
               w23 <= 2^256 - 1 *)
          ; "" -: bn.not   w24, w31, FG0
          
          (* Get a flag that is set if C or D is odd.
               FG0.L <= C[0] | D[0] *)
          ; "" -: bn.lid   x20, 0(x15)
          ; "" -: bn.lid   x21, 0(x16)
          ; "" -: bn.or    w20, w20, w21, FG0
          
          (* Select a mask for adding moduli to C and D (should do this if v is even
             and at least one of C and D is odd).
               w23 <= (!FG1.L && FG0.L) ? 2^256 - 1 : 0 *)
          ; "" -: bn.sel   w24, w31, w24, FG1.L
          ; "" -: bn.sel   w24, w24, w31, FG0.L
          
          (* Clear flags for group 0. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          
          (* Conditionally add m to C.
               dmem[dptr_C..dptr_C+(plen*32)] <= (!v[0] && (C[0] | D[0])) ? C + m : C *)
          ; "" -: addi     x2, x12, 0
          ; "" -: addi     x3, x15, 0
          ; "" -: loop     x30
          (* w20 <= C[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= m[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= m[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= C[i] + (m[i] & w23) + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* C[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))
          
          (* Capture the final carry bit in a register to use as the MSB for the
             shift. *)
          ; "" -: bn.addc  w23, w31, w31, FG0
          
          (* Shift C to the right 1 if FG1.L is unset.
               dmem[dptr_C..dptr_C+(plen*32)] <= FG1.L ? C : C >> 1 *)
          ; "" -: addi     x3, x15, 0
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* Clear flags for group 0. *)
          ; "" -: bn.sub   w31, w31, w31, FG0
          
          (* Conditionally add a to D.
               dmem[dptr_A..dptr_A+(plen*32)] <= (!u[0] && (A[0] | B[0])) ? A + m : A *)
          ; "" -: addi     x2, x11, 0
          ; "" -: addi     x3, x16, 0
          ; "" -: loop     x30
          (* w20 <= A[i] *)
          ; "" -: bn.lid   x20, 0(x3)
          (* w21 <= m[i] *)
          ; "" -: bn.lid   x21, 0(x2++)
          (* w21 <= m[i] & w24 *)
          ; "" -: bn.and   w21, w21, w24, FG0
          (* w20, FG0.C <= A[i] + (m[i] & w23) + FG0.C *)
          ; "" -: bn.addc  w20, w20, w21, FG0
          (* A[i] <= w20 *)
          ; "" -: loopend (bn.sid   x20, 0(x3++))
          
          (* Capture the final carry bit in a register to use as the MSB for the
             shift. *)
          ; "" -: bn.addc  w23, w31, w31, FG0
          
          (* Shift D to the right 1 if FG1.L is unset.
               dmem[dptr_A..dptr_A+(plen*32)] <= FG1.L ? A : A >> 1 *)
          ; "" -: addi     x3, x16, 0
          ; "" -: jal      x1, "bignum_rshift1_if_not_fg1L"%string
          
          (* End of loop; "" -: no-op so we don't end on a jump. *)
          ; "" -: nop

          (* FG0.Z <= u[0] == 1 *)
          ; "" -: bn.addi  w23, w31, 1, FG0
          ; "" -: bn.lid   x20, 0(x17++)
          ; "" -: bn.cmp   w20, w23, FG0
       
          (* Get the FG0.Z flag into a register.
               x2 <= CSRs[FG0] & 8 = FG0.Z << 3 *)
          ; "" -: csrrs    x2, CSR_FG0, x0
          ; "" -: andi     x2, x2, 8
       
          (* If the flag is unset (x2 == 0) then we already know u != 1; "" -: in this
             case GCD(a, m) != 1 and the modular inverse cannot be computed. This
             should never happen under normal operation, so panic and abort the program
             immediately. *)
          ; "" -: bne      x2, x0, "_modinv_u_low_ok"
          ; "" -: unimp
       
          (* x31 <= plen - 1
             FG0.Z <= (u[1] | ... | u[plen - 1] == 0) *)
          ; "_modinv_u_low_ok" -: bn.mov   w23, w31
          ; "" -: addi     x2, x0, 1
          ; "" -: sub      x31, x30, x2
          ; "" -: loop     x31
          ; "" -: bn.lid   x20, 0(x17++)
          ; "" -: loopend (bn.or    w23, w20, w23, FG0)
       
          (* Get the FG0.Z flag into a register.
               x2 <= CSRs[FG0] & 8 = FG0.Z << 3 *)
          ; "" -: csrrs    x2, CSR_FG0, x0
          ; "" -: andi     x2, x2, 8
       
          (* If the flag is unset (x2 == 0) then we know u != 1; in this case GCD(a,
             m) != 1 and the modular inverse cannot be computed. This should never
             happen under normal operation, so panic and abort the program immediately. *)
          ; "" -: bne      x2, x0, "_modinv_u_ok"
          ; "" -: unimp
       
          (* Done; the modular inverse is stored in A. *)
          ; "_modinv_u_ok" -: ret
        ]%otbn%string).
  
  (* Full modinv function. *)
  Definition modinv_fn : otbn_function :=
    ltac:(make_function "modinv"%string modinv_labels_and_insns).

  (* Uncomment to print the string version of all the instructions for comparison *)
  (*
  Require ISA.ToString.
  Require ISA.Labels.
  Local Open Scope string_scope.
  Check List.map2.
  Search string bool.
  Search string.
  Print Ascii.Ascii.
  Definition newline : string :=
    String (Ascii.Ascii false true false true false false false false) EmptyString.
  Definition modinv_dis :=
    Eval compute in
      (String.concat newline
      (List.map2
         (fun lbl i =>
            let istr := ToString.insn_to_string (label_params:=Labels.string_label_parameters) i in
            if String.eqb lbl ""
            then istr
            else String.append (String.append (String.append lbl ":") newline) istr
         )
         modinv_labels_and_insns)).
  Print modinv_dis.
  *)
End Defs.

(* TODO: move *)
Lemma eval_zeroes {width} {word : word.word width} {word_ok : word.ok word} n
  : eval (word:=word) (repeat (word.of_Z 0) n) = 0.
Proof.
  induction n; [ reflexivity | ].
  cbn [repeat]. rewrite eval_cons, IHn.
  rewrite word.unsigned_of_Z_0.
  lia.
Qed.

Section Proofs.
  Context {word32 : word.word 32} {word32_ok : word.ok word32}.
  Context {word256 : word.word 256} {word256_ok : word.ok word256}.
  Context {regfile : map.map reg word32} {regfile_ok : map.ok regfile}.
  Context {wregfile : map.map wreg word256} {wregfile_ok : map.ok wregfile}.
  Context {flagfile : map.map flag bool} {flagfile_ok : map.ok flagfile}.
  Context {mem : map.map word32 byte} {mem_ok : map.ok mem}.
  Add Ring wring32: (@word.ring_theory 32 word32 word32_ok).
  Add Ring wring256: (@word.ring_theory 256 word256 word256_ok).

  (* TODO: move *)
  Lemma addi_0_r v : addi_spec v 0 = v.
  Proof.
    cbv [addi_spec]. rewrite word.add_0_r.
    destruct_one_match; [ reflexivity | lia ].
  Qed.
  Lemma addi_0_l imm : 0 <= imm -> addi_spec (word.of_Z 0) imm = (word.of_Z imm).
  Proof.
    cbv [addi_spec]. intros. rewrite word.add_0_l.
    destruct_one_match; [ reflexivity | lia ].
  Qed.

  (* TODO: move and integrate with simplify_side_conditions *)
  Lemma pointer_iteration_bounds (p : word32) (len i : nat) :
    word.unsigned p + 32 * Z.of_nat len < DMEM_BYTES ->
    (0 < len)%nat ->
    (0 < i)%nat ->
    word.unsigned (word.add p (word.of_Z (Z.of_nat (len - i) * 32))) + 32 < DMEM_BYTES.
  Proof.
    intros. pose proof word.unsigned_range p.
    assert (DMEM_BYTES < 2^32) by (vm_compute; reflexivity).
    rewrite word.unsigned_add, word.unsigned_of_Z_nowrap by lia.
    cbv [word.wrap]. rewrite Z.mod_small by lia.
    destr (i <? len)%nat; [ rewrite Nat2Z.inj_sub by lia
                          | replace (len - i)%nat with 0%nat; lia ].
    lia.
  Qed.

  Lemma app_eq_same_length_l {A} :
    forall (a b c d : list A),
      length a = length c ->
      a ++ b = c ++ d ->
      a = c.
  Proof.
    induction a; intros; destruct c; cbn [List.length] in *; [ reflexivity | lia | lia | ].
    cbn [List.app] in *.
    lazymatch goal with H : _ :: _ = _ :: _ |- _ => inversion H; subst; clear H end.
    erewrite IHa; [ reflexivity | lia | ].
    eassumption.    
  Qed.

  Lemma app_eq_same_length_r {A} :
    forall (a b c d : list A),
      length b = length d ->
      a ++ b = c ++ d ->
      b = d.
  Proof.
    induction a; intros; destruct c; subst; cbn [List.app] in *; subst; cbn [List.length] in *;
      rewrite ?app_length in *; [ congruence | lia | lia | ].
    lazymatch goal with H : _ :: _ = _ :: _ |- _ => inversion H; subst; clear H end.
    eapply IHa; eauto.
  Qed.

  Lemma skipn_last {A} d :
    forall n (a : list A),
      length a = S n -> List.skipn n a = [last a d].
  Proof.
    induction n; intros.
    { destruct a as [| ? [| ? ?] ]; cbn [List.length] in *; [ lia | reflexivity | lia ]. }
    { destruct a; cbn [List.length] in *; [ lia | ].
      cbn [List.skipn]. rewrite IHn by lia.
      cbn [last]. destruct_one_match; [ | reflexivity ].
      cbn [List.length] in *; lia. }
  Qed.

  Lemma skipn_cons_impl {A} :
    forall n a (l1 l2 : list A),
      List.skipn n l1 = a :: l2 ->
      List.skipn (S n) l1 = l2.
  Proof. induction n; intros; destruct l1; cbn [List.skipn] in *; try congruence; eauto. Qed.

  Ltac find_regs :=
    lazymatch goal with
      |- eventually after1 _ (otbn_busy  _ ?regs ?wregs ?flags ?dmem _ _) => regs end.
  Ltac find_wregs :=
    lazymatch goal with
      |- eventually after1 _ (otbn_busy  _ ?regs ?wregs ?flags ?dmem _ _) => wregs end.
  Ltac find_flags :=
    lazymatch goal with
      |- eventually after1 _ (otbn_busy  _ ?regs ?wregs ?flags ?dmem _ _) => flags end.
  Ltac find_dmem :=
    lazymatch goal with
      |- eventually after1 _ (otbn_busy  _ ?regs ?wregs ?flags ?dmem _ _) => dmem end.

  Lemma modinv_correct :
    forall regs wregs flags dmem cstack lstack
           n a m A B C D u v pa pm pA pB pC pD pu pv R,
      (* ensure there is enough space on the loop and call stacks *)
      (length lstack < 6)%nat ->
      (length cstack < 8)%nat ->
      (* ensure a is invertible mod m *)
      Z.gcd (eval a) (eval m) = 1 ->
      (* length of bignums is nonzero *)
      (0 < n)%nat ->
      (* bignum lengths are all n *)
      length a = n ->
      length m = n ->
      length A = n ->
      length B = n ->
      length C = n ->
      length D = n ->
      length u = n ->
      length v = n ->
      (* pointers are all wide-word aligned *)
      is_word_aligned 32 pa = true ->
      is_word_aligned 32 pm = true ->
      is_word_aligned 32 pA = true ->
      is_word_aligned 32 pB = true ->
      is_word_aligned 32 pC = true ->
      is_word_aligned 32 pD = true ->
      is_word_aligned 32 pu = true ->
      is_word_aligned 32 pv = true ->
      (* none of the buffers overflows DMEM *)
      word.unsigned pa + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pm + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pA + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pB + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pC + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pD + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pu + 32 * Z.of_nat n < DMEM_BYTES ->
      word.unsigned pv + 32 * Z.of_nat n < DMEM_BYTES ->
      (* assign input values to registers *)
      map.get regs (gpreg x11) = Some pa ->
      map.get regs (gpreg x12) = Some pm ->
      map.get regs (gpreg x13) = Some pA ->
      map.get regs (gpreg x14) = Some pB ->
      map.get regs (gpreg x15) = Some pC ->
      map.get regs (gpreg x16) = Some pD ->
      map.get regs (gpreg x17) = Some pu ->
      map.get regs (gpreg x18) = Some pv ->
      map.get regs (gpreg x20) = Some (word.of_Z 20) ->
      map.get regs (gpreg x21) = Some (word.of_Z 21) ->
      map.get regs (gpreg x30) = Some (word.of_Z (Z.of_nat n)) ->
      map.get wregs (wdreg w31) = Some (word.of_Z 0) ->
      (* inputs need to be disjoint *)
      (bignum_at (word:=word256) pa a
       * bignum_at (word:=word256) pm m
       * bignum_at (word:=word256) pA A
       * bignum_at (word:=word256) pB B
       * bignum_at (word:=word256) pC C
       * bignum_at (word:=word256) pD D
       * bignum_at (word:=word256) pu u
       * bignum_at (word:=word256) pv v
       * R)%sep dmem ->
      returns
        (fetch:=fetch_ctx [modinv_fn])
        "modinv"%string regs wregs flags dmem cstack lstack
        (fun regs' wregs' flags' dmem' =>
           (exists A B C D u v,
               (bignum_at (word:=word256) pa a
                * bignum_at (word:=word256) pm m
                * bignum_at (word:=word256) pA A
                * bignum_at (word:=word256) pB B
                * bignum_at (word:=word256) pC C
                * bignum_at (word:=word256) pD D
                * bignum_at (word:=word256) pu u
                * bignum_at (word:=word256) pv v
                * R)%sep dmem'
               /\ (eval A * eval a) mod (eval m) = 1)
           /\ clobbers [] flags flags'
           /\ clobbers [] wregs wregs'
           /\ clobbers [gpreg x2; gpreg x3; gpreg x5] regs regs').
  Proof.
    cbv [modinv_fn modinv_labels_and_insns returns]. intros. set (nlimbs:=n).

    (* helpful global assertions *)
    assert (DMEM_BYTES < 2^32) by (vm_compute; reflexivity).
    assert (Z.of_nat nlimbs < DMEM_BYTES)
      by (subst nlimbs; pose proof word.unsigned_range pa; lia).
    assert (Z.of_nat nlimbs * 32 < 2^32)
      by (subst nlimbs; pose proof word.unsigned_range pa; lia).

    repeat straightline_step.

    (* Loop to zeroize A, B, C, D for i = n-1..0 *)
    let regs := find_regs in
    let wregs := find_wregs in
    let flags := find_flags in
    let dmem := find_dmem in
    let loop_end_pc := find_loop_end in
    eapply loop_invariant
      with
      (iters:=nlimbs)
      (end_pc:=loop_end_pc)
      (invariant :=
         fun i regs' wregs' flags' dmem' =>
           map.get regs' (gpreg x2) = Some (addi_spec (word.of_Z 0) 31)
           /\ map.get regs' (gpreg x3) = Some (word.add pA
                                              (word.of_Z (Z.of_nat (nlimbs - i)*32)))
           /\ map.get regs' (gpreg x4) = Some (word.add pB
                                              (word.of_Z (Z.of_nat (nlimbs - i)*32)))
           /\ map.get regs' (gpreg x5) = Some (word.add pC
                                              (word.of_Z (Z.of_nat (nlimbs - i)*32)))
           /\ map.get regs' (gpreg x6) = Some (word.add pD
                                              (word.of_Z (Z.of_nat (nlimbs - i)*32)))
           /\ map.get wregs' (wdreg w31) = Some (word.of_Z 0)
           /\ (bignum_at pa a
                 ⋆ bignum_at pm m
                 ⋆ bignum_at pA (repeat (word.of_Z 0) (nlimbs - i) ++ List.skipn (nlimbs - i) A)
                 ⋆ bignum_at pB (repeat (word.of_Z 0) (nlimbs - i) ++ List.skipn (nlimbs - i) B)
                 ⋆ bignum_at pC (repeat (word.of_Z 0) (nlimbs - i) ++ List.skipn (nlimbs - i) C)
                 ⋆ bignum_at pD (repeat (word.of_Z 0) (nlimbs - i) ++ List.skipn (nlimbs - i) D)
                 ⋆ bignum_at pu u
                 ⋆ bignum_at pv v * R)%sep dmem'
           /\ clobbers [] flags flags'
           /\ clobbers [] wregs wregs'
           /\ clobbers [gpreg x3; gpreg x4; gpreg x5; gpreg x6] regs regs').
    { reflexivity. }
    { reflexivity. }
    { simplify_side_condition. reflexivity. }
    { rewrite word.unsigned_of_Z_nowrap by lia. reflexivity. }
    { lia. }
    { lia. }
    { (* prove invariant holds at start *)
      ssplit; simplify_side_condition; zsimplify; try reflexivity; rewrite ?Nat.sub_diag;
        lazymatch goal with
        | |- Some ?v = Some (word.add ?p _) =>
            subst v; rewrite Z.mul_0_l, word.add_0_r, addi_0_r; reflexivity
        | |- clobbers _ _ _ => solve_clobbers
        | |- sep _ _ _ => assumption
        end. }
    { (* invariant step; proceed through loop and prove invariant still holds *)
      intro i; intros.
      repeat lazymatch goal with
             | H : _ /\ _ |- _ => destruct H
             | H : exists _, _ |- _ => destruct H
             end.

      (* pose bounds for all the pointers at this point in the iteration *)
      pose proof pointer_iteration_bounds pA nlimbs (S i) ltac:(assumption) ltac:(lia) ltac:(lia).
      pose proof pointer_iteration_bounds pB nlimbs (S i) ltac:(assumption) ltac:(lia) ltac:(lia).
      pose proof pointer_iteration_bounds pC nlimbs (S i) ltac:(assumption) ltac:(lia) ltac:(lia).
      pose proof pointer_iteration_bounds pD nlimbs (S i) ltac:(assumption) ltac:(lia) ltac:(lia).
      
      (* rewrite the seplogic statement to expose the words we're going to store *)
      lazymatch goal with
      | H : sep (sep _ (bignum_at _ _)) _ ?m |- context[?m] =>
          seprewrite_in (split_bignum_expose_nth (nlimbs - S i) pA) H;
          [ rewrite app_length, repeat_length, skipn_length; lia .. | ];
          seprewrite_in (split_bignum_expose_nth (nlimbs - S i) pB) H;
          [ rewrite app_length, repeat_length, skipn_length; lia .. | ];
          seprewrite_in (split_bignum_expose_nth (nlimbs - S i) pC) H;
          [ rewrite app_length, repeat_length, skipn_length; lia .. | ];
          seprewrite_in (split_bignum_expose_nth (nlimbs - S i) pD) H;
          [ rewrite app_length, repeat_length, skipn_length; lia .. | ]
      end.
      extract_ex1_and_emp_in_hyps.

      repeat straightline_step.

      eapply eventually_loop_end; [ reflexivity .. | ].
      simplify_side_condition. track_registers_update.
 
      (* clear unused seplogic clauses from context *)
      repeat match goal with H : sep _ _ ?m |- _ => clear dependent m end.

      destruct_one_match.
      { (* case: i = 0, loop ends *)
        intros; subst. eapply eventually_done.
        left. do 4 eexists; ssplit; [ .. | reflexivity ]; mapsimpl;
              lazymatch goal with
              | |- Some ?v = Some (word.add _ _) =>
                  subst v; rewrite <-word.add_assoc; do 2 f_equal; apply word.unsigned_inj;
                  rewrite word.unsigned_add, !word.unsigned_of_Z_nowrap by lia;
                  cbv [word.wrap]; rewrite Z.mod_small by lia; lia
              | _ => idtac
              end; [ ].
        rewrite Nat.sub_0_r.
        rewrite !skipn_all2, !app_nil_r by lia.

        (* assert a few properties to disassemble and reassemble lists *)
        assert (repeat (word.of_Z (word:=word256) 0) nlimbs
                = repeat (word.of_Z 0) (nlimbs - 1) ++ [word.of_Z 0] ++ []) as split_repeat.
        { rewrite app_nil_r.
          change [word.of_Z (word:=word256) 0] with (repeat (word.of_Z (word:=word256) 0) 1).
          rewrite <-repeat_app. f_equal; lia. }

        
        repeat lazymatch goal with
               | |- context [bignum_at ?p (repeat (word.of_Z 0) nlimbs)] =>
                   seprewrite (split_bignum_expose_nth (nlimbs - 1) p);
                   [ rewrite repeat_length; lia .. | ];
                   extract_ex1_and_emp_in_goal;
                   ssplit; [ | apply repeat_length | apply split_repeat ]
               end.

        (* reconstruct contents of lists *)
        repeat lazymatch goal with
               | H : repeat _ _ ++ List.skipn _ _ = ?a ++ [_] ++ _ |- _ =>
                   let H' := fresh in
                   pose proof H as H';
                   apply app_eq_same_length_l in H; [ subst | rewrite repeat_length; lia ];
                   apply app_inv_head in H'; cbn [List.app] in H';
                   rewrite skipn_last with (d:=word.of_Z 0) in H' by lia;
                   inversion H'; subst; clear H'
               end.

        ecancel_assumption. }
      { (* case: 0 < i, loop continues *)
        intros; subst. eapply eventually_done.
        left. do 4 eexists; ssplit; [ .. | reflexivity ]; mapsimpl;
              lazymatch goal with
              | |- Some ?v = Some (word.add _ _) =>
                  subst v; rewrite <-word.add_assoc; do 2 f_equal; apply word.unsigned_inj;
                  rewrite word.unsigned_add, !word.unsigned_of_Z_nowrap by lia;
                  cbv [word.wrap]; rewrite Z.mod_small by lia; lia
              | _ => idtac
              end; [ ].

        repeat lazymatch goal with
               | |- context [bignum_at ?p (repeat _ _ ++ _)] =>
                   seprewrite (split_bignum_expose_nth (nlimbs - S (S i)) p);
                   [ rewrite app_length, repeat_length, skipn_length; lia .. | ];
                   extract_ex1_and_emp_in_goal;
                   ssplit; [
                   | apply repeat_length
                   | replace (nlimbs - S i)%nat with (S (nlimbs - S (S i)))%nat by lia;
                     cbn [repeat]; rewrite repeat_cons, app_assoc; reflexivity ]
               end.
        

        (* reconstruct contents of lists *)
        repeat lazymatch goal with
               | H : repeat _ _ ++ List.skipn _ _ = ?a ++ [_] ++ _ |- _ =>
                   let H' := fresh in
                   pose proof H as H';
                   apply app_eq_same_length_l in H; [ subst | rewrite repeat_length; lia ];
                   apply app_inv_head in H'; cbn [List.app] in H';
                   rewrite (skipn_cons_impl _ _ _ _ H')
               end.

        ecancel_assumption. } }

    (* invariant implies postcondition (i.e. post-loop code) *)    
    rewrite Nat.sub_0_r, !List.skipn_all2, app_nil_r by lia.
    intros.
    repeat lazymatch goal with
           | H : exists _, _ |- _ => destruct H
           | H : _ /\ _ |- _ => destruct H
           | H : Some _ = Some _ |- _ => inversion H; clear H; subst
           | _ => progress subst
           end.
    simplify_side_condition.

    track_registers_combine.

    (* We can now clear references to the initial values of the temp buffers. *)
    clear dependent A.
    clear dependent B.
    clear dependent C.
    clear dependent D.

    repeat straightline_step.

    (* next instruction should be bn.sid for A[0] = 1 *)
    (* we're storing to only one index of the bignum; temporarily decompose *)
    lazymatch goal with
    | H : sep (sep _ (bignum_at _ _)) _ ?m |- context[?m] =>
        seprewrite_in (split_bignum_expose_nth 0 pA) H; [ rewrite repeat_length; lia .. | ];
        rewrite word.add_0_r in H
    end.
    extract_ex1_and_emp_in_hyps.

    straightline_step.
    (* bn.sid introduces a new seplogic condition we don't need, clear it *)
    multimatch goal with
    | H1 : sep _ _ ?m1, H2: sep _ _ ?m2 |- _ =>
        lazymatch goal with
        | |- context [m1] => clear H2
        | |- context [m2] => clear H1
        end
    end.
    straightline_step.

    (* Recompose the list *)
    lazymatch goal with
    | H : sep (word_at ?p ?x)
            (sep (bignum_at ?p ?l1) (sep (bignum_at (word.add ?p ?off) ?l2) ?R)) ?m,
        H1 : length ?l1 = 0%nat,
          H2 : List.repeat ?z ?n = ?l1 ++ [_] ++ ?l2
      |- _ =>
        destruct l1; [ | discriminate H1 ]; clear H1;
        let H2' := fresh in
        apply repeat_eq_cons in H2; destruct H2 as [H2 H2'];
        assert (S (length l2) = n) by (subst; rewrite repeat_length; lia);
        let H' := fresh in
        assert (exists l : list word256,
              eval l = 1
              /\ sep (bignum_at p l) R m) as H';
        [ exists (x :: l2); ssplit | clear H; destruct H' as [? [? ?]] ]
    end.
    { (* eval = 1 *)
      subst. rewrite eval_cons, eval_zeroes.
      subst_lets. rewrite word.unsigned_add, word.unsigned_of_Z_0, word.unsigned_of_Z_1.
      cbv [word.wrap]. rewrite Z.mod_small; lia. }
    { (* seplogic condition *)
      seprewrite (split_bignum_nth 0%nat); [ cbn [length]; lia .. | ].
      cbn [List.firstn List.skipn nth]; rewrite Z.mul_0_l, word.add_0_r.
      ecancel_assumption. }

    print_next_insn.



    
    (* make assert exists above maybe? *)
      1-2:cbn [length]; try lia.
      1:lia.
      ecancel_
    Print bignum_at.
    Search bignum_at.
    lazymatch goal with
    | H : length ?x = 0%nat |- _ => destruct x; [ | discriminate H ]
    end.
    seprewrite_in bignum_at_nil H3.
    extract_ex1_and_emp_in_hyps.

    (* next instruction should be bn.sid for D[0] = 1 *)
    (* we're storing to only one index of the bignum; temporarily decompose *)
    lazymatch goal with
    | H : sep (sep _ (bignum_at _ _)) _ ?m |- context[?m] =>
        seprewrite_in (split_bignum_expose_nth 0 pD) H; [ rewrite repeat_length; lia .. | ];
        rewrite word.add_0_r in H
    end.
    extract_ex1_and_emp_in_hyps.

    straightline_step.

    repeat straightline_step.

    print_next_insn.
 
    eapply eventually_ret; [ reflexivity | eassumption | ].
    ssplit; try reflexivity; [ | solve_clobbers .. ].
    ecancel_assumption.
  Qed.

End Proofs.
