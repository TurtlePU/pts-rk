(** The actual original binary proof tree supplies the input length. The
    doubled cut supplies a tower of the required cubic height at that length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticSubstitutionComposition ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticDomainSyntax
 ArithmeticDoubleTowerDomain ArithmeticTowerSyntax ArithmeticTowerDeductions ArithmeticHalvingDeductions
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCutCubicHeight ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews ArithmeticBottomBinarySize ArithmeticBinaryLength ArithmeticCheckerFacts
 ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticWitnessAssignments
 ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticCheckerArithmetization ArithmeticInductionSyntax.
Module ArithmeticCutTreeBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax
 ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCutCubicHeight.ArithmeticCutCubicHeight
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.

Definition at_value D t:=subst_formula (fun _=>t) D.
Lemma at_var D i : at_value D (Var i)=domain_at D i.
Proof. unfold at_value,domain_at;apply variables_substitution. Qed.
Lemma at_value_rename D t f : rename_formula f (at_value D t)=at_value D (rename_term f t).
Proof. apply rename_subst_formula. Qed.
Lemma at_value_subst D t s : subst_formula s (at_value D t)=at_value D (subst_term s t).
Proof. unfold at_value;apply ArithmeticSubstitutionComposition.formula_comp. Qed.
Definition cut:=at_value ArithmeticDoubleTowerDomain.domain.
Definition supplied:=at_value tower_domain.
Lemma height_rename l f : rename_term f (height l)=height (rename_term f l).
Proof. reflexivity. Qed.
Lemma height_subst l s : subst_term s (height l)=height (subst_term s l).
Proof. reflexivity. Qed.

Definition prefix G i k (H:derives G (domain_at tower_domain i)) (L:derives G (Le k (Var i))) :
 derives G (supplied k).
Proof.
 assert (A:derives G (All (Imp (domain_at tower_domain (S i))
  (Imp (Le (Var 0) (Var (S i))) (domain_at tower_domain 0))))).
 { apply all_intro,ArithmeticTowerDeductions.downward. }
 pose proof (all_elim _ _ k A) as K;unfold inst in K;cbn [subst_formula] in K;
 unfold domain_at in K;rewrite !subst_rename_formula in K.
 eapply imp_elim;[eapply imp_elim;[exact K|rewrite <-at_var in H;exact H]|exact L].
Defined.
Lemma cut_shape p : cut p=Ex (And (half (shift_term p) (Var 0)) (domain_at tower_domain 0)).
Proof.
 unfold cut,at_value,ArithmeticDoubleTowerDomain.domain;cbn [subst_formula].
 unfold domain_at;rewrite subst_rename_formula;rewrite <-variables_substitution;reflexivity.
Qed.
Definition length_bound G V R p c t l (MR:derives G (model V R (Succ V)))
 (P:derives G (root_point V R p c t l)) : derives G (Le (numeral 76) l).
Proof.
 pose proof (push 3 V G _ MR) as M;unfold raise in M;rewrite model_rename in M.
 pose proof (push 3 V G _ (and_left _ _ _ P)) as F;unfold raise in F;rewrite fact_rename in F.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (unpack_node G V R c (bottom_claim t) MR (and_right _ _ _ P))].
 unfold raise;cbn [rename_formula];rewrite numeral_rename.
 eapply (ArithmeticBottomBinarySize.bottom_size _ _ _ (up 3 t) (Var 2) (Var 1));[apply under;exact M|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact F]. split.
 - match goal with |- derives (?D::?J) _ => pose proof (and_left _ _ _ (here J D)) as E end; unfold up in E;rewrite claim_rename in E;apply symmetry;exact E.
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition supplied_height G V R p c t l (MR:derives G (model V R (Succ V)))
 (P:derives G (root_point V R p c t l)) (D:derives G (cut p)) : derives G (supplied (height l)).
Proof.
 pose proof (length_bound _ _ _ _ _ _ _ MR P) as L.
 pose proof (and_right _ _ _ (ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ MR (and_left _ _ _ P))) as B.
 rewrite cut_shape in D;eapply ex_elim;[exact D|].
 unfold shift_formula,supplied;rewrite at_value_rename,height_rename.
 apply (prefix _ 0);[eapply and_right;apply here|].
 eapply below_half;[eapply ArithmeticOrderDeductions.transitive;[apply (numeral_order 64 76);lia|apply under;exact (renaming _ _ S L)]|
 apply under;exact (renaming _ _ S B)|eapply and_left;apply here].
Defined.
End ArithmeticCutTreeBudget.
Print Assumptions ArithmeticCutTreeBudget.length_bound.
Print Assumptions ArithmeticCutTreeBudget.supplied_height.
