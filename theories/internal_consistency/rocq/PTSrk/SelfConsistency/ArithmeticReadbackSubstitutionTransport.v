(** Construct ORIGINAL substitution on both endpoints of two actual ReadN
    facts, together with its counted Standard transport. Auxiliary models
    and both output terms are existentially constructed inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCommonChain ArithmeticConstructedSubstitutionInput
 ArithmeticConstructedSubstitutionSyntax ArithmeticConstructedSubstitution.
Module ArithmeticReadbackSubstitutionTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition inner W n t v u z i d:=BEx d
 (ArithmeticConstructedSubstitutionSyntax.package (shift_term W) (shift_term n) Zero
  (shift_term u) (shift_term z) (Var 0) (shift_term t) (shift_term i) (shift_term v)).
Definition result W n t v u z c d:=BEx c
 (inner (shift_term W) (shift_term n) (shift_term t) (shift_term v) (shift_term u) (shift_term z) (Var 0) (shift_term d)).
Lemma inner_rename W n t v u z i d rho : rename_formula rho (inner W n t v u z i d)=inner (rename_term rho W) (rename_term rho n) (rename_term rho t) (rename_term rho v) (rename_term rho u) (rename_term rho z) (rename_term rho i) (rename_term rho d).
Proof. unfold inner,BEx;cbn [rename_formula];rewrite ArithmeticConstructedSubstitutionSyntax.package_rename,!rename_shift;reflexivity. Qed.
Lemma result_rename W n t v u z c d rho : rename_formula rho (result W n t v u z c d)=result (rename_term rho W) (rename_term rho n) (rename_term rho t) (rename_term rho v) (rename_term rho u) (rename_term rho z) (rename_term rho c) (rename_term rho d).
Proof. unfold result,BEx;cbn [rename_formula];rewrite inner_rename,!rename_shift;reflexivity. Qed.
Lemma inner_subst W n t v u z i d rho : subst_formula rho (inner W n t v u z i d)=inner (subst_term rho W) (subst_term rho n) (subst_term rho t) (subst_term rho v) (subst_term rho u) (subst_term rho z) (subst_term rho i) (subst_term rho d).
Proof. unfold inner,BEx;cbn [subst_formula];rewrite ArithmeticConstructedSubstitutionSyntax.package_subst,!lift_shift;reflexivity. Qed.
Lemma result_subst W n t v u z c d rho : subst_formula rho (result W n t v u z c d)=result (subst_term rho W) (subst_term rho n) (subst_term rho t) (subst_term rho v) (subst_term rho u) (subst_term rho z) (subst_term rho c) (subst_term rho d).
Proof. unfold result,BEx;cbn [subst_formula];rewrite inner_subst,!lift_shift;reflexivity. Qed.
Definition inner_intro G W n t v u z i d j (BJ:derives G (Le j d))
 (HP:derives G (ArithmeticConstructedSubstitutionSyntax.package W n Zero u z j t i v)) : derives G (inner W n t v u z i d).
Proof. apply (ex_intro _ _ j);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticConstructedSubstitutionSyntax.package_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption. Defined.
Definition result_intro G W n t v u z c d i (BI:derives G (Le i c))
 (HP:derives G (inner W n t v u z i d)) : derives G (result W n t v u z c d).
Proof. apply (ex_intro _ _ i);cbn [inst subst_formula subst_term replace_zero];rewrite inner_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption. Defined.
Definition after_counts G W R N H S n t v u z c d i j
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (HB:derives G (ArithmeticReadbackCommonChain.result W R N S (Succ n) t c v))
 (HU:derives G (ArithmeticReadbackCommonChain.result W R N S n u d z))
 (BJ:derives G (Le j d))
 (SB:derives G (ArithmeticStandardProgram.fact W S (Succ n) t i v))
 (SU:derives G (ArithmeticStandardProgram.fact W S n u j z)) : derives G (inner W n t v u z i d).
Proof.
 eapply inner_intro;[exact BJ|].
 apply (ArithmeticConstructedSubstitution.transport G W R N H S n Zero u z j t i v).
 eapply ArithmeticConstructedSubstitutionInput.introduce.
 - exact (ArithmeticStandardChainSyntax.original G W W W W R N H S HM).
 - exact (ArithmeticStandardChainSyntax.normal G W W W W R N H S HM).
 - exact (ArithmeticStandardChainSyntax.head G W W W W R N H S HM).
 - exact (ArithmeticStandardChainSyntax.standard G W W W W R N H S HM).
 - apply zero.
 - eapply and_left;exact HU.
 - eapply and_left;eapply and_right;exact HU.
 - exact SU.
 - eapply and_left;eapply and_right;exact HB.
 - exact SB.
Defined.
Definition after_body G W R N H S n t v u z c d i
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (HB:derives G (ArithmeticReadbackCommonChain.result W R N S (Succ n) t c v))
 (HU:derives G (ArithmeticReadbackCommonChain.result W R N S n u d z))
 (SB:derives G (ArithmeticStandardProgram.fact W S (Succ n) t i v)) : derives G (inner W n t v u z i d).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HU))) as CT.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardChainSyntax.common_rename in PM.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite ArithmeticReadbackCommonChain.result_rename in PB.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite ArithmeticReadbackCommonChain.result_rename in PU.
 pose proof (renaming _ _ Datatypes.S SB) as PS;rewrite ArithmeticStandardProgram.fact_rename in PS.
 unfold ArithmeticReadbackCommonChain.counted in CT.
 eapply ex_elim;[exact CT|].
 unfold shift_formula;rewrite inner_rename.
 eapply after_counts;[relax PM|relax PB|relax PU|eapply and_left;apply here|relax PS|eapply and_right;apply here].
Defined.
Definition from_results G W R N H S n t v u z c d
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (HB:derives G (ArithmeticReadbackCommonChain.result W R N S (Succ n) t c v))
 (HU:derives G (ArithmeticReadbackCommonChain.result W R N S n u d z)) : derives G (result W n t v u z c d).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HB))) as CT.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardChainSyntax.common_rename in PM.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite ArithmeticReadbackCommonChain.result_rename in PB.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite ArithmeticReadbackCommonChain.result_rename in PU.
 unfold ArithmeticReadbackCommonChain.counted in CT.
 eapply ex_elim;[exact CT|].
 unfold shift_formula;rewrite result_rename.
 eapply result_intro;[eapply and_left;apply here|].
 eapply after_body;[relax PM|relax PB|relax PU|eapply and_right;apply here].
Defined.
Definition construct G B V R T C X U Y W R1 N1 H1 S1 n t v u z c d
 (HB:derives G (ArithmeticReadbackCommonChain.input B V R T (Succ n) t c v))
 (HU:derives G (ArithmeticReadbackCommonChain.input C X U Y n u d z))
 (HM:derives G (ArithmeticStandardChainSyntax.common W R1 N1 H1 S1))
 (CB:derives G (ArithmeticReadbackCommonChain.capacities B V W))
 (CU:derives G (ArithmeticReadbackCommonChain.capacities C X W)) : derives G (result W n t v u z c d).
Proof.
 exact (from_results G W R1 N1 H1 S1 n t v u z c d HM
  (ArithmeticReadbackCommonChain.export G B V R T W R1 N1 H1 S1 (Succ n) t c v HB HM CB)
  (ArithmeticReadbackCommonChain.export G C X U Y W R1 N1 H1 S1 n u d z HU HM CU)).
Defined.
End ArithmeticReadbackSubstitutionTransport.
Print Assumptions ArithmeticReadbackSubstitutionTransport.construct.
