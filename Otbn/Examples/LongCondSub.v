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
Require Import Otbn.Linker.Linker.
Require Import Otbn.Util.Map.
Require Import Otbn.Util.Loops.
Require Import Otbn.Semantics.Semantics.
Require Import Otbn.Semantics.Properties.
Require Import Otbn.Semantics.Tactics.StraightlineStep.
Import ListNotations.
Import ISA.Coercions.
Local Open Scope Z_scope.

(*** Conditional subtraction of two multi-limb bignums. ***)

From Coq Require Import Bool.
From Coq Require Import Lia.
From Coq Require Import ZArith.
From Coq Require Import Znumtheory.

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

    Lemma if_mod_distr (t : bool) (a b n : Z) :
      (if t then a mod n else b mod n) = (if t then a else b) mod n.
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

    (** The following bounds on [B + D] come out of [nia], but [nia] takes a
        long time to discover this in the context of the full proof. *)
    Lemma AC_lt_BD_le (a n A B C D : Z) :
      0 <= a < n ->
      0 < A*a - B*n <= a ->
      0 <= D*n - C*a <= n ->
      A + C < n ->
      B + D <= a.
    Proof. nia. Qed.

    Lemma AC_ge_BD_ge (a n A B C D : Z) :
      0 <= a < n ->
      0 < A*a - B*n <= a ->
      0 <= D*n - C*a <= n ->
      n <= A + C ->
      a <= B + D.
    Proof. nia. Qed.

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

    Lemma pos_even_le (z : Z) (Heven : Z.odd z = false) (Hpos : 0 < z) :
      2 <= z.
    Proof.
      destruct (z =? 1) eqn:H1; repeat bool_to_prop_once.
      { rewrite H1 in Heven.
        cbn in Heven.
        inversion Heven. }
      { lia. }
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

    Ltac brute_force_mod_2 :=
      solve [
          (* The easy cases are solved immediately. *)
          auto |
          (* Otherwise, brute force all possible even/odd assignments. Rewrite
             all hypotheses, variables, and goals as equations mod 2. *)
          repeat match goal with
                 | H : @eq Z ?a ?b |- _ =>
                   let H' := fresh in
                   fail_if_mod a 2;
                   fail_if_mod b 2;
                   assert (H' : a mod 2 = b mod 2) by (rewrite H; reflexivity);
                   clear H
                 | _ : ?H |- _ => push_mod_down_in H 2
                 | [ |- ?G ] => push_mod_down_in G 2
                 end;
          (* Apply any existing hypotheses. *)
          repeat match goal with
                 | z : Z |- _ =>
                   match goal with
                   | H : z mod 2 = _ |- _ =>
                     rewrite H in *
                   end
                 end;
          (* For each [Z], check both possible parities. *)
          repeat match goal with
                 (* Try to solve it right now. *)
                 | H : false = true \/ false = true |- _ =>
                   (* [lia] doesn't figure this one out. *)
                   destruct H as [H' | H']; inversion H'
                 | _ => progress cbn in *
                 | _ => lia
                 (* Pick a variable to branch on. *)
                 | z : Z |- _ =>
                   match z with
                   | nbits => fail 1 | abits => fail 1
                   | _ =>
                     match goal with
                     | H : z mod 2 = _ |- _ => fail 2
                     | _ =>
                       let Hz := fresh in
                       destruct (Z.odd z) eqn:Hz;
                       [ apply odd_mod_2 in Hz | apply even_mod_2 in Hz];
                       try rewrite Hz in *
                     end
                   end
                 end
        ].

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
      | (_, Word u, Word v) => u * v
      end.

    Lemma odd_step_non_increasing (s : state) (H : invariant s) :
      u_v_prod (odd_step s) <= u_v_prod s.
    Proof.
      destruct_state s.
      unfold odd_step, u_v_prod, invariant in *.
      simplify_words.

      destruct_odd_u_v u v;
        destruct (v <? u) eqn:Huv;
        repeat bool_to_prop_once;
        cbn;
        repeat match goal with
               | _ => rewrite Z.mod_small
               | _ => nia
               end.
    Qed.

    Definition u_or_v_even (s : state) : Prop :=
      match s with
      | (_, Word u, Word v) =>
        Z.odd u = false \/ Z.odd v = false
      end.

    Lemma odd_step_u_or_v_even (s : state) (H : invariant s) :
      u_or_v_even (odd_step s).
    Proof.
      destruct_state s.
      unfold odd_step, invariant, u_or_v_even in *.
      simplify_words.

      (* Throw away unnecessary bits. *)
      destruct_head'_and.
      clear dependent a; clear dependent n; clear dependent A;
        clear dependent B; clear dependent C; clear dependent D.

      destruct_odd_u_v u v;
        destruct (v <? u) eqn:Huv;
        repeat bool_to_prop_once;
        cbn;
        try rewrite !even_mod_2 in *;
        try rewrite !odd_mod_2 in *;
        try rewrite <- !Zmod_div_mod by (try apply Z.pow_pos_nonneg;
                                         try apply Zpow_facts.Zpower_divide;
                                         lia);
        (* Pick the subtraction, if there is one. Otherwise [auto] will figure
           it out. *)
        try match goal with
        | [ |- (_ - _) mod 2 = 0 \/ _ ] => left
        | [ |- _ \/ (_ - _) mod 2 = 0 ] => right
        end;
        brute_force_mod_2.
    Qed.

    Lemma even_step_shrinks
          (s : state)
          (H : invariant s)
          (Heven : u_or_v_even s) :
      u_v_prod (even_step s) <= (u_v_prod s) / 2.
    Proof.
      destruct_state s.
      unfold even_step, u_v_prod, invariant, u_or_v_even in *.
      simplify_words.

      destruct_odd_u_v u v;
      [ (* [u] and [v] cannot both be even by [Heven]. *)
        destruct_head'_and;
        destruct_head'_or;
        match goal with
        | H : false = true |- _ => inversion H
        | H : true = false |- _ => inversion H
        end | | ];
      cbn;
      repeat match goal with
             | H : Z.odd _ = true |- _ => apply odd_mod_2 in H
             | H : Z.odd _ = false |- _ => apply even_mod_2 in H
             | _ => split
             | _ => rewrite Z.mod_small
             | _ => Z.div_mod_to_quot_rem; nia
             end.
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
      | (Word a, _, _, _, _, _, _, _) => a
      end.
    Definition state_get_n (s : state) :=
      match s with
      | (_, Word n, _, _, _, _, _, _) => n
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
      match mod_inverse_consttime (to_word a) (to_word n) with
      | Some (Word ainv) =>
        0 <= ainv < n /\
        (ainv * a) mod n = 1
      | None => Z.gcd a n <> 1
      end.
    Proof.
      (* Tidy up the loop. *)
      unfold mod_inverse_consttime.
      simplify_words.
      rewrite !Z.mod_small by
          (repeat first [split | apply Z.pow_gt_1 | lia]).

      (* Discard the both even case. *)
      destruct (negb (Z.odd a) && negb (Z.odd n)) eqn:both_even;
        repeat bool_to_prop_once;
        [ destruct_head'_and; apply gcd_even_even; trivial | ].

      lazymatch goal with |- context [while ?t ?b ?l ?i] => pattern (while t b l i) end.
      remember ((fun '(_,i) => Z.to_nat (abits + nbits - i)) : state * Z -> nat) as measure.
      lazymatch goal with |- ?P (while ?t ?b ?l ?s) =>
                          replace l with (measure s)
      end.
      eapply (while.by_invariant
                (fun '(s, i) =>
                   invariant s /\
                   u_v_prod s <= a * n / 2^i /\
                   0 <= i /\
                   state_get_a s = a /\
                   state_get_n s = n)); subst measure.
      { (* Invariant holds in the beginning. *)
        unfold invariant, u_v_prod.
        repeat split; try rewrite Z.div_1_r; try solve [trivial | lia]. }
      { intros [s i].
        intros [Hinv [Hprod [Hi [Hpreserve_a Hpreserve_n]]]].
        destruct (i <? abits + nbits) eqn:Hbranch; repeat bool_to_prop_once.
        { (* If the loop continued, the invariant is preserved. *)
          destruct_head'_and.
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
          destruct s as [[[[[[[[a'] [n']] [A]] [B]] [C]] [D]] [u]] [v]].
          unfold invariant, state_get_a, state_get_n, u_v_prod in *.
          rewrite Hpreserve_a in *; rewrite Hpreserve_n in *.
          clear dependent a'; clear dependent n'.

          destruct_head'_and.
          clear dependent C; clear dependent D.

          (* First, show [u = Z.gcd a n], by way of [v = 0]. *)
          assert (Hzero : u * v = 0).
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
          match goal with
          | H : u = Z.gcd a n |- _ => rewrite H in *; clear dependent u
          end.

          destruct (Z.gcd a n =? 1) eqn:Hgcd; repeat bool_to_prop_once.
          { (* There is a mod inverse *)
            rewrite Hgcd in *.
            split; try lia.
            rewrite <- (Z.mod_add (A*a) (-B) n) by lia.
            rewrite <- (Z.mod_1_l n) by lia.
            f_equal; nia. }
          { (* No mod inverse *) trivial. } } }
      { (* fuel <= measure *)
        subst; lia. }
    Qed.

  End BinaryExtendedGCD.
End BinaryExtendedGCD.


Section Defs.
  Import ISA.Notations.

  Definition condsub_fn : otbn_function :=
    ("condsub"%string,
      map.empty,
      [[
          loop     x30, 5
          ; (* w20 <= A[i] *)
          bn.lid   x20, 0(x3++)
          ; (* w21 <= C[i] *)
          bn.lid   x21, 0(x4++)
          ; (* w23, FG0.C <= A[i] + C[i] + FG0.C *)
          bn.addc  w23, w20, w21
          ; (* w20 <= m[i] *)
          bn.lid   x20, 0(x2++)
          ; (* FG1.C <= w23 <? m[i] + FG1.C *)
          bn.cmpb  w23, w20, FG1
          ; 

    /* Capture FG1.C as a mask that is all 1s if we should subtract the modulus.
         w26 <= FG1.C ? 0 : 2^256 - 1 */
    /* Capture ~FG0.C & FG1.C as a mask that is all 1s if we should subtract
       the modulus.
         w26 <= (~FG0.C & FG1.C) ? 0 : 2^256 - 1 */
    bn.subb  w23, w31, w31, FG0
    bn.subb  w26, w31, w31, FG1
    bn.not   w26, w26
    bn.or    w26, w23, w26
      [[ lw   x2, 0(x12)
         ; lw   x3, 0(x13)
         ; add  x5, x2, x3
         ; sw   x5, 0(x12)
         ; ret ]]%otbn).
End Defs.

Section Proofs.
  Context {word32 : word.word 32} {word32_ok : word.ok word32}.
  Context {word256 : word.word 256} {word256_ok : word.ok word256}.
  Context {regfile : map.map reg word32} {regfile_ok : map.ok regfile}.
  Context {wregfile : map.map wreg word256} {wregfile_ok : map.ok wregfile}.
  Context {flagfile : map.map flag bool} {flagfile_ok : map.ok flagfile}.
  Context {mem : map.map word32 byte} {mem_ok : map.ok mem}.
  Add Ring wring32: (@word.ring_theory 32 word32 word32_ok).
  Add Ring wring256: (@word.ring_theory 256 word256 word256_ok).
  
  Lemma add_mem_correct :
    forall regs wregs flags dmem cstack lstack a b pa pb Ra Rb,
      is_word_aligned 4 pa = true ->
      is_word_aligned 4 pb = true ->
      word.unsigned pa + 4 < DMEM_BYTES ->
      word.unsigned pb + 4 < DMEM_BYTES ->
      map.get regs (gpreg x12) = Some pa ->
      map.get regs (gpreg x13) = Some pb ->
      (* note: the separation-logic setup does not require the operands to be disjoint *)
      (word32_at pa a * Ra)%sep dmem ->
      (word32_at pb b * Rb)%sep dmem ->
      returns
        (fetch:=fetch_ctx [add_mem_fn])
        "add_mem"%string regs wregs flags dmem cstack lstack
        (fun regs' wregs' flags' dmem' =>
           (word32_at pa (word.add a b) * Ra)%sep dmem'
           /\ clobbers [] flags flags'
           /\ clobbers [] wregs wregs'
           /\ clobbers [gpreg x2; gpreg x3; gpreg x5] regs regs').
  Proof.
    cbv [add_mem_fn returns]. intros; subst.

    repeat straightline_step.

    eapply eventually_ret; [ reflexivity | eassumption | ].
    ssplit; try reflexivity; [ | solve_clobbers .. ].
    ecancel_assumption.
  Qed.

End Proofs.
