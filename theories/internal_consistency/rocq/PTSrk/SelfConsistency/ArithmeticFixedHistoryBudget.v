(** Fixed data and carrier bounds for standardizing a literal normal history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticStandardBounds ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
Module ArithmeticFixedHistoryBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

(** f: B,R,N,T,M,Q,I,U,Z,H,S,X,n,t,c,L. *)
Definition raw (f:nat->term):=Add (f 0) (Add (f 2) (f 4)).
Definition work f p:=ArithmeticAffineIterationEnvelope.value (raw f) Zero p.
Definition fields (f:nat->term):=Add (raw f) (Add (f 6) (work f (f 6))).
Definition carrier (f:nat->term):=Add (raw f) (Add (ArithmeticStandardBounds.limit (f 0)) (ArithmeticTermTowerBounds.iterate ArithmeticStandardRecoveryCapacity.fixed_height (fields f))).
Definition domain (f:nat->term):=Add (carrier f) (Add (f 6) (work f (f 6))).
Lemma raw_rename f rho : rename_term rho (raw f)=raw (fun z=>rename_term rho (f z)).
Proof. unfold raw;cbn [rename_term];reflexivity. Qed.
Lemma raw_subst f sigma : subst_term sigma (raw f)=raw (fun z=>subst_term sigma (f z)).
Proof. unfold raw;cbn [subst_term];reflexivity. Qed.
Lemma work_rename f p rho : rename_term rho (work f p)=work (fun z=>rename_term rho (f z)) (rename_term rho p).
Proof. unfold work;cbn [rename_term];rewrite !ArithmeticAffineIterationEnvelope.value_rename,!raw_rename;reflexivity. Qed.
Lemma work_subst f p sigma : subst_term sigma (work f p)=work (fun z=>subst_term sigma (f z)) (subst_term sigma p).
Proof. unfold work;cbn [subst_term];rewrite !ArithmeticAffineIterationEnvelope.value_subst,!raw_subst;reflexivity. Qed.
Lemma fields_rename f rho : rename_term rho (fields f)=fields (fun z=>rename_term rho (f z)).
Proof. unfold fields;cbn [rename_term];rewrite !raw_rename,!work_rename;reflexivity. Qed.
Lemma fields_subst f sigma : subst_term sigma (fields f)=fields (fun z=>subst_term sigma (f z)).
Proof. unfold fields;cbn [subst_term];rewrite !raw_subst,!work_subst;reflexivity. Qed.
Lemma carrier_rename f rho : rename_term rho (carrier f)=carrier (fun z=>rename_term rho (f z)).
Proof. unfold carrier;cbn [rename_term];rewrite !raw_rename,!ArithmeticStandardBounds.limit_rename,!ArithmeticTermTowerBounds.iterate_rename,!fields_rename;reflexivity. Qed.
Lemma carrier_subst f sigma : subst_term sigma (carrier f)=carrier (fun z=>subst_term sigma (f z)).
Proof. unfold carrier;cbn [subst_term];rewrite !raw_subst,!ArithmeticStandardBounds.limit_subst,!ArithmeticTermTowerBounds.iterate_subst,!fields_subst;reflexivity. Qed.
Lemma domain_rename f rho : rename_term rho (domain f)=domain (fun z=>rename_term rho (f z)).
Proof. unfold domain;cbn [rename_term];rewrite !carrier_rename,!work_rename;reflexivity. Qed.
Lemma domain_subst f sigma : subst_term sigma (domain f)=domain (fun z=>subst_term sigma (f z)).
Proof. unfold domain;cbn [subst_term];rewrite !carrier_subst,!work_subst;reflexivity. Qed.
Definition original_raw G f : derives G (Le (f 0) (raw f)).
Proof. apply extend_right. Defined.
Definition normal_raw G f : derives G (Le (f 2) (raw f)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition step_raw G f : derives G (Le (f 4) (raw f)).
Proof. eapply transitive;apply extend_left. Defined.
Definition raw_carrier G f : derives G (Le (raw f) (carrier f)).
Proof. apply extend_right. Defined.
Definition identity_cover G f : derives G (Le (ArithmeticStandardBounds.limit (f 0)) (carrier f)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition standard_cover G f n t j (HN:derives G (Le n (fields f)))
 (HT:derives G (Le t (fields f))) (HJ:derives G (Le j (fields f))) :
 derives G (Le (ArithmeticStandardRecoveryCapacity.limit n t j) (carrier f)).
Proof. eapply transitive;[exact (ArithmeticStandardRecoveryCapacity.tower_bound G (fields f) n t j HN HT HJ)|].
 eapply transitive;apply extend_left. Defined.
Definition raw_fields G f : derives G (Le (raw f) (fields f)).
Proof. apply extend_right. Defined.
Definition work_fields G f p j (HP:derives G (Le p (f 6))) (HJ:derives G (Le j (work f p))) : derives G (Le j (fields f)).
Proof. eapply transitive;[exact HJ|eapply transitive;[apply ArithmeticAffineIterationEnvelope.monotone;exact HP|]].
 eapply transitive;apply extend_left. Defined.
Definition carrier_domain G f : derives G (Le (carrier f) (domain f)).
Proof. apply extend_right. Defined.
Definition count_domain G f : derives G (Le (f 6) (domain f)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition work_domain G f p j (HP:derives G (Le p (f 6))) (HJ:derives G (Le j (work f p))) : derives G (Le j (domain f)).
Proof. eapply transitive;[exact HJ|eapply transitive;[apply ArithmeticAffineIterationEnvelope.monotone;exact HP|]].
 eapply transitive;apply extend_left. Defined.
End ArithmeticFixedHistoryBudget.
Print Assumptions ArithmeticFixedHistoryBudget.standard_cover.
