(** Trace-carrier funding for the literal relativized source. The decoded tree, original model and normalized workspace are witnessed together. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTraceCutWorkspace ArithmeticCutCheckerTrace ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticCutTreeBudget ArithmeticTypedSourceBinaryBudget.
Module ArithmeticFundedSourceTrees.
Import ArithmeticTraceCutWorkspace.ArithmeticTraceCutWorkspace.
Import ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticCutTreeBudget.ArithmeticCutTreeBudget.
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

Definition data V R p c t l:=And (root_point V R p c t l)
 (And (ArithmeticTypedSourceBinaryBudget.budget l c) (funded V l)).
Definition tree V R p:=ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (data (up 3 V) (up 3 R) (up 3 p) (Var 2) (Var 1) (Var 0)).
Definition interpretation V p:=BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (tree (shift_term V) (Var 0) (shift_term p))).
Lemma data_rename V R p c t l f : rename_formula f (data V R p c t l)=
 data (rename_term f V) (rename_term f R) (rename_term f p) (rename_term f c) (rename_term f t) (rename_term f l).
Proof. unfold data;cbn [rename_formula];rewrite root_point_rename,ArithmeticTypedSourceBinaryBudget.budget_rename,funded_rename;reflexivity. Qed.
Lemma data_subst V R p c t l f : subst_formula f (data V R p c t l)=
 data (subst_term f V) (subst_term f R) (subst_term f p) (subst_term f c) (subst_term f t) (subst_term f l).
Proof. unfold data;cbn [subst_formula];rewrite root_point_subst,ArithmeticTypedSourceBinaryBudget.budget_subst,funded_subst;reflexivity. Qed.
Lemma tree_rename V R p f : rename_formula f (tree V R p)=tree (rename_term f V) (rename_term f R) (rename_term f p).
Proof. unfold tree;rewrite block_rename,data_rename,!up_rename;reflexivity. Qed.
Lemma tree_subst V R p f : subst_formula f (tree V R p)=tree (subst_term f V) (subst_term f R) (subst_term f p).
Proof. unfold tree;rewrite block_subst,data_subst,!lifted_up;reflexivity. Qed.
Lemma interpretation_rename V p f : rename_formula f (interpretation V p)=interpretation (rename_term f V) (rename_term f p).
Proof. unfold interpretation,BEx;cbn [rename_formula];rewrite model_rename,tree_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition from_tree G V R p (M:derives G (model V R (Succ V))) (Q:derives G (root V R p)) (D:derives G (cut V)) (W:derives G (Le (Add p p) V)) :
 derives G (tree V R p).
Proof.
 pose proof (push 3 V G _ M) as K;unfold raise in K;rewrite model_rename in K.
 pose proof (push 3 V G _ W) as SW;pose proof (push 3 V G _ D) as H;unfold raise,cut in H;rewrite at_value_rename in H.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Q];unfold raise;rewrite tree_rename.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>Var i)).
 - intros i L;apply under;apply ArithmeticClauseAssignments.variable_bound;exact L.
 - rewrite data_subst,!assign_up;apply and_intro;[apply here|]. apply and_intro.
   + eapply ArithmeticTypedSourceBinaryBudget.bound;[apply under;exact K|eapply and_left;apply here].
   + eapply (from_cut _ _ (up 3 p));[apply under;exact H| | |apply under;exact SW].
     * eapply transitive;[apply (numeral_order 64 76);lia|eapply length_bound;[apply under;exact K|apply here]].
     * eapply and_right;eapply ArithmeticBinaryLength.binary_lower;[apply under;exact K|eapply and_left;apply here].
Defined.
Definition actual G (D:derives G (domain_at ArithmeticDoubleTowerDomain.domain 0)) (H:derives G (embed ArithmeticCheckerArithmetization.A)) :
 derives G (interpretation (Var 0) (Var 1)).
Proof.
 pose proof (renaming _ _ S (ArithmeticTraceCutWorkspace.trace_bound G H)) as SW;pose proof (renaming _ _ S D) as SD;rewrite at_rename in SD.
 eapply ex_elim;[apply binary_root,H|].
 unfold shift_formula;rewrite interpretation_rename;unfold interpretation.
 apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula];
 rewrite ArithmeticHornModelSubstitution.original_model_subst,tree_subst;
 cbn [subst_term replace_zero];apply and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_left;eapply and_right;apply here|].
 eapply from_tree;[eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here| |apply under;exact SW].
 apply under;change (derives (map (rename_formula S) G) (at_value ArithmeticDoubleTowerDomain.domain (Var 1)));rewrite at_var;exact SD.
Defined.
Definition sentence:=All (Imp (domain_at ArithmeticDoubleTowerDomain.domain 0)
 (All (Imp (domain_at ArithmeticDoubleTowerDomain.domain 0)
  (Imp (relativize ArithmeticDoubleTowerDomain.domain (embed ArithmeticCheckerArithmetization.A))
   (interpretation (Var 0) (Var 1)))))).
Theorem restricted : derives [] sentence.
Proof.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro;eapply actual;[apply under,here|].
 eapply backward;[eapply ArithmeticCutCheckerTrace.matrix_equivalence;[apply under,here|]|apply here].
 apply assumption;cbn [In map];right;right;left;unfold shift_formula;rewrite at_rename;reflexivity.
Qed.
End ArithmeticFundedSourceTrees.
Print Assumptions ArithmeticFundedSourceTrees.actual.
Print Assumptions ArithmeticFundedSourceTrees.restricted.
