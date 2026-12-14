(** Bounded history invariant for scope and the iterated affine code envelope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
Module ArithmeticNormalHistoryCodeSyntax.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Definition point B R M K S e n L l j i t:=Imp (Eq (Add i j) l)
 (Imp (digitF L (width M) i t) (entry B R K S e j n t)).
Definition at_time B R M K S e n L l j:=ArithmeticBoundedQuantifierBlocks.alls 2 (domain M)
 (point (up 2 B) (up 2 R) (up 2 M) (up 2 K) (up 2 S) (up 2 e) (up 2 n) (up 2 L) (up 2 l) (up 2 j) (Var 1) (Var 0)).
Definition property B R M K S e n L l:=at_time (shift_term B) (shift_term R) (shift_term M) (shift_term K) (shift_term S) (shift_term e) (shift_term n) (shift_term L) (shift_term l) (Var 0).
Lemma point_rename B R M K S e n L l j i t rho : rename_formula rho (point B R M K S e n L l j i t)=
 point (rename_term rho B) (rename_term rho R) (rename_term rho M) (rename_term rho K) (rename_term rho S) (rename_term rho e) (rename_term rho n) (rename_term rho L) (rename_term rho l) (rename_term rho j) (rename_term rho i) (rename_term rho t).
Proof. unfold point;cbn [rename_formula rename_term];rewrite bounded_digit_rename,entry_rename;reflexivity. Qed.
Lemma at_rename B R M K S e n L l j rho : rename_formula rho (at_time B R M K S e n L l j)=
 at_time (rename_term rho B) (rename_term rho R) (rename_term rho M) (rename_term rho K) (rename_term rho S) (rename_term rho e) (rename_term rho n) (rename_term rho L) (rename_term rho l) (rename_term rho j).
Proof. unfold at_time;rewrite all_block_rename,point_rename,domain_rename,!up_rename;reflexivity. Qed.
Lemma point_subst B R M K S e n L l j i t sigma : subst_formula sigma (point B R M K S e n L l j i t)=
 point (subst_term sigma B) (subst_term sigma R) (subst_term sigma M) (subst_term sigma K) (subst_term sigma S) (subst_term sigma e) (subst_term sigma n) (subst_term sigma L) (subst_term sigma l) (subst_term sigma j) (subst_term sigma i) (subst_term sigma t).
Proof. unfold point;cbn [subst_formula subst_term];rewrite bounded_digit_subst,entry_subst;reflexivity. Qed.
Lemma at_subst B R M K S e n L l j sigma : subst_formula sigma (at_time B R M K S e n L l j)=
 at_time (subst_term sigma B) (subst_term sigma R) (subst_term sigma M) (subst_term sigma K) (subst_term sigma S) (subst_term sigma e) (subst_term sigma n) (subst_term sigma L) (subst_term sigma l) (subst_term sigma j).
Proof. unfold at_time;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,domain_subst,!lifted_up;reflexivity. Qed.
Lemma at_bounded B R M K S e n L l j : bounded (at_time B R M K S e n L l j).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply digit_bounded|apply entry_bounded]]. Qed.
Lemma property_inst B R M K S e n L l j : inst j (property B R M K S e n L l)=at_time B R M K S e n L l j.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next B R M K S e n L l : subst_formula next_subst (property B R M K S e n L l)=
 at_time (shift_term B) (shift_term R) (shift_term M) (shift_term K) (shift_term S) (shift_term e) (shift_term n) (shift_term L) (shift_term l) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,!next_shift;reflexivity. Qed.
Definition use_at G B R M K S e n L l j i t (HA:derives G (at_time B R M K S e n L l j))
 (HI:derives G (Le i M)) (HE:derives G (Eq (Add i j) l))
 (HD:derives G (digitF L (width M) i t)) : derives G (entry B R K S e j n t).
Proof.
 pose (f:=fun z=>match z with 0=>t|_=>i end).
 assert (HB:forall z,z<2->derives G (Le (f z) (domain M))).
 { intros [|[|z]] Hz;try lia;unfold f,domain.
 - eapply ArithmeticNormalHistoryNodeSyntax.digit_range;exact HD.
 - eapply transitive;[exact HI|eapply transitive;[apply successor_right,reflexive|apply forget_successor,ArithmeticExponentLaws.lower]]. }
 pose proof (assigned 2 G (domain M) _ f HB HA) as DX;rewrite point_subst,!assign_up in DX.
 exact (imp_elim _ _ _ (imp_elim _ _ _ DX HE) HD).
Defined.
Definition counts M C H b L l:=All (ArithmeticNormalHistoryNodeSyntax.property M C H b L l).
Lemma counts_rename M C H b L l rho : rename_formula rho (counts M C H b L l)=
 counts (rename_term rho M) (rename_term rho C) (rename_term rho H) (rename_term rho b) (rename_term rho L) (rename_term rho l).
Proof. unfold counts,ArithmeticNormalHistoryNodeSyntax.property;cbn [rename_formula];
 rewrite ArithmeticNormalHistoryNodeSyntax.at_rename,!rename_shift;reflexivity. Qed.
Definition count_at G M C H b L l S j i t
 (HC:derives G (counts M C H b L l)) (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b l) S))
 (HI:derives G (Le i M)) (HE:derives G (Eq (Add i j) l))
 (HD:derives G (digitF L (width M) i t)) : derives G (ArithmeticBoundedTermNodes.entry C H S t).
Proof.
 pose proof (all_elim G _ j HC) as HA;rewrite ArithmeticNormalHistoryNodeSyntax.property_inst in HA.
 eapply ArithmeticBoundedTermNodes.enlarge;
 [|exact (ArithmeticNormalHistoryNodeSyntax.use_at G M C H b L l j i t HA HI HE HD)].
 eapply transitive;[apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|eapply right_equality;[exact HE|apply extend_left]]|exact HB].
Defined.
End ArithmeticNormalHistoryCodeSyntax.
Print Assumptions ArithmeticNormalHistoryCodeSyntax.use_at.
Print Assumptions ArithmeticNormalHistoryCodeSyntax.count_at.
