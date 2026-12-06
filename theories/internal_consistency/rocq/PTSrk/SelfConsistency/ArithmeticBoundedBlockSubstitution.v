(** Explicit bounded existential instantiation by any finite assignment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticFormulaActions
  ArithmeticSubstitutionComposition ArithmeticDigitSubstitution ArithmeticBoundedQuantifierBlocks.
Module ArithmeticBoundedBlockSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticSubstitutionComposition.ArithmeticSubstitutionComposition
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition tail k (s:nat->term) := fun i=>s (k+i).
Definition cons t (s:nat->term) := fun i=>match i with 0=>t|S i=>s i end.
Lemma body_inst A s t : inst t (subst_formula (lift_subst s) A)=subst_formula (cons t s) A.
Proof. unfold inst;rewrite formula_comp;apply subst_formula_ext;intros [|i];
  cbn [cons lift_subst subst_term replace_zero];[reflexivity|apply instantiate_shift_term]. Qed.
Lemma bound_inst V s t : inst t (Le (Var 0) (subst_term (lift_subst s) (shift_term V)))=
  Le t (subst_term s V).
Proof. rewrite lift_shift;cbn [inst subst_formula subst_term replace_zero];rewrite instantiate_shift_term;reflexivity. Qed.
Lemma tail_cons k s A : subst_formula (cons (s k) (tail (S k) s)) A=subst_formula (tail k s) A.
Proof. apply subst_formula_ext;intros [|i];unfold cons,tail;f_equal;lia. Qed.
Lemma tail_shift k s V : subst_term (tail k s) (shift_term V)=subst_term (tail (S k) s) V.
Proof. unfold shift_term;rewrite subst_rename_term;apply subst_term_ext;intro i;unfold tail;f_equal;lia. Qed.
Definition introduce k : forall G V A s,
  (forall i,i<k->derives G (Le (s i) (subst_term (tail k s) V)))->
  derives G (subst_formula s A)->derives G (subst_formula (tail k s) (exists_block k V A)).
Proof.
  induction k;intros G V A s HB HA;[exact HA|].
  cbn [exists_block BEx subst_formula].
  apply (ex_intro _ _ (s k));change (derives G
    (And (inst (s k) (Le (Var 0) (subst_term (lift_subst (tail (S k) s)) (shift_term V))))
      (inst (s k) (subst_formula (lift_subst (tail (S k) s)) (exists_block k (shift_term V) A))))).
  rewrite bound_inst,body_inst,tail_cons;apply and_intro;[apply HB;lia|].
  apply IHk;[intros i Hi;rewrite tail_shift;apply HB;lia|exact HA].
Defined.
End ArithmeticBoundedBlockSubstitution.
Print Assumptions ArithmeticBoundedBlockSubstitution.introduce.
