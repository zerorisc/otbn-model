Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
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
Require Import Otbn.Examples.WideAdd.
Require Import Otbn.Semantics.Clobbers.
Require Import Otbn.ISA.ISA.
Require Import Otbn.Lib.Bignum.
Require Import Otbn.Lib.BignumProperties.
Require Import Otbn.Linker.Linker.
Require Import Otbn.Util.Map.
Require Import Otbn.Semantics.Semantics.
Require Import Otbn.Semantics.Properties.
Require Import Otbn.Semantics.Tactics.StraightlineStep.
Require Import Otbn.Util.Tactics.Zsimplify.
Require Import Otbn.Util.Tactics.SubstLets.
Import ListNotations.
Import ISA.Coercions.
Local Open Scope Z_scope.

(*** Simple program that adds two 256-bit values from memory. ***)

Section Defs.
  Import ISA.Notations.

  Definition STORE_CONST (w : wdr) (wptr dptr : gpr) (imm : Z) : list (insn (label:=string)) :=
    [[
        bn.addi  w, w31, imm, FG0
        ; bn.sid wptr, 0(dptr)
    ]]%otbn.
  Definition SET_ALL (wptr dptr iters : gpr)  : list (insn (label:=string)) :=
    [[
          loop iters
          ; loopend(bn.sid   wptr, 0(dptr++))
    ]]%otbn.

  (*
    Pseudocode:

    addi  x4, x3, 0
    loop  x30, 1
      bn.sid  x0, 0(x4++)
    li    x20, 20
    bn.addi w20, w31, 1    
    bn.sid  x20, 0(x3)
   *)
  Definition set_bignum_eq_one_fn : otbn_function :=
    ("set_bignum_eq_one"%string,
      map.empty,
      [[ addi     x4, x3, 0 ]]
        +++ SET_ALL x0 x4 x30
        +++ [[ li x20, 20 ]]
        +++ STORE_CONST w20 x20 x3 1)%otbn.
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

  Definition macro_fetch_equiv
    {label} (fetch : label * nat -> option (insn (label:=label)))
    (macro : list insn) (pc : label * nat) : Prop :=
    forall n : nat,      
      (n < length macro)%nat ->
      exists i,
        nth_error macro n = Some i
        /\ fetch (fold_left (fun pc _ => advance_pc pc) (seq 0 n) pc) = Some i.

  Lemma store_const_macro_correct :
    forall regs wregs flags dmem cstack lstack pc
           fetch (w : wdr) wptr wptr_w dptr imm
           (x : word256) dptr_x R,
      (length lstack < 8)%nat ->
      is_word_aligned 32 dptr_x = true ->
      word.unsigned dptr_x + 32 < DMEM_BYTES ->
      map.get regs (gpreg dptr) = Some dptr_x ->
      map.get regs (gpreg wptr) = Some wptr_w ->
      map.get wregs (wdreg w0) = Some (word.of_Z 0) ->
      0 <= word.unsigned wptr_w < 32 ->
      lookup_wdr (word.unsigned wptr_w) = w ->
      (word_at dptr_x x * R)%sep dmem ->
      macro_fetch_equiv fetch (STORE_CONST w wptr dptr imm) pc ->
      eventually (after1 (fetch:=fetch))
        (fun st =>
           match st with
           | otbn_busy pc regs' wregs' flags' dmem' cstack' lstack' =>
               (word_at (word:=word256) dptr_x (word.of_Z imm) * R)%sep dmem'
               /\ clobbers [wdreg w] wregs wregs'
               /\ clobbers [flagM FG0; flagL FG0; flagZ FG0; flagC FG0] flags flags'
               /\ clobbers [] regs regs'                    
               /\ cstack' = cstack
               /\ lstack' = lstack
           | _ => False
           end) (otbn_busy pc regs wregs flags dmem cstack lstack).
  Proof.
    
  Qed.
  

  Lemma set_bignum_eq_one_correct :
    forall regs wregs flags dmem cstack lstack (x : list word256) xlen dptr_x R,
      (length lstack < 8)%nat ->
      is_word_aligned 32 dptr_x = true ->
      word.unsigned dptr_x + 32 * word.unsigned xlen < DMEM_BYTES ->
      map.get regs (gpreg x3) = Some dptr_x ->
      map.get regs (gpreg x30) = Some xlen ->
      map.get wregs (wdreg w0) = Some (word.of_Z 0) ->
      0 <= eval x <= 2^(256*word.unsigned xlen) ->
      word.unsigned xlen = Z.of_nat (length x) ->
      (length x <> 0)%nat ->
      (32 * Z.of_nat (length x) < 2^32) ->
      (bignum_at dptr_x x * R)%sep dmem ->
      returns
        (fetch:=fetch_ctx [set_bignum_eq_one_fn])
        "set_bignum_eq_one"%string regs wregs flags dmem cstack lstack
        (fun regs' wregs' flags' dmem' =>           
           (exists x : list word256, eval x = 1 /\ (bignum_at dptr_x x * R)%sep dmem')
           /\ clobbers [flagM FG0; flagL FG0; flagZ FG0; flagC FG0] flags flags'
           /\ clobbers [wdreg w2; wdreg w3] wregs wregs'
           /\ clobbers [gpreg x2; gpreg x3] regs regs').
  Proof.
    cbv [set_bignum_eq_one_fn returns]. intros; subst.

    straightline_step.

    Set Printing Implicit.

    print_next_insn.

    eapply eventually_ret; [ reflexivity | eassumption | ].
    ssplit; try reflexivity; [ | solve_clobbers .. ].
    ecancel_assumption.
  Qed.

End Proofs.
