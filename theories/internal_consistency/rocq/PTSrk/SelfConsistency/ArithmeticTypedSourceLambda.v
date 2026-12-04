(** A bounded existential source lambda packet whose classifier grade and scripts are constructed internally. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceProductGrade.
Module ArithmeticTypedSourceLambda.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.

Lemma fits_rename W xs f : rename_formula f (fits W xs)=fits (rename_term f W) (map (rename_term f) xs).
Proof. induction xs;[reflexivity|cbn [fits map rename_formula];rewrite IHxs;reflexivity]. Qed.
Lemma qt_rename op xs f : rename_term f (query op xs)=query op (map (rename_term f) xs).
Proof. apply invoke_rename. Qed.
Lemma pi_heads_rename n D A B U V da db ia ib c f : map (rename_term f) (pi_heads n D A B U V da db ia ib c)=pi_heads (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f B) (rename_term f U) (rename_term f V) (rename_term f da) (rename_term f db) (rename_term f ia) (rename_term f ib) (rename_term f c).
Proof. unfold pi_heads,pi,pi_script,sort;cbn [map];rewrite !qt_rename;cbn [map];rewrite ?binary_rename,?ArithmeticArgumentPruning.unary_rename,?binary_rename;reflexivity. Qed.
Lemma lam_heads_rename n D A t U V u da dt ia it f : map (rename_term f) (lam_heads n D A t U V u da dt ia it)=lam_heads (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f t) (rename_term f U) (rename_term f V) (rename_term f u) (rename_term f da) (rename_term f dt) (rename_term f ia) (rename_term f it).
Proof. unfold lam_heads,lam,pi,lam_script;cbn [map];rewrite !qt_rename;cbn [map];rewrite ?binary_rename,?ArithmeticArgumentPruning.unary_rename,?binary_rename;reflexivity. Qed.

Definition type_mono G n D t c K (H:derives G (Le c K)) :
 derives G (Le (query Typing [n;D;t;sort c]) (query Typing [n;D;t;sort K])).
Proof. repeat first [apply reflexive|exact H|apply pair_monotone]. Defined.
Definition lower_pi G W n D A B U V da db ia ib c K (H:derives G (Le c K))
 (Q:derives G (fits W (pi_heads n D A B U V da db ia ib K))):
 derives G (fits W (pi_heads n D A B U V da db ia ib c)).
Proof.
 apply and_intro;[eapply transitive;[apply type_mono;exact H|head_bound Q]|apply and_intro].
 - eapply transitive;[apply type_mono;exact H|head_bound Q].
 - exact (and_right _ _ _ (and_right _ _ _ Q)).
Defined.
Definition assembled G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (HA:derives G (body P n D A (sort a) U da ia))
 (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (point P (Succ n) (ext D U) t B u K dt it e j h hv))
 (QL:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it)))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b))))
 (GR:derives G (ArithmeticTypedSourceProductGrade.grade (syntax_bound P) (syntax_table P) av bv (ArithmeticTypedSourceProductGrade.ceiling a b))):
 derives G (packet P n D (lam A t) (pi A B)).
Proof.
 pose proof (push 2 (syntax_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (syntax_bound P) G _ NA) as PNA;unfold raise in PNA;unfold nat_value in PNA;rewrite fact_rename in PNA;cbn [map rename_term] in PNA.
 pose proof (push 2 (syntax_bound P) G _ NB) as PNB;unfold raise in PNB;unfold nat_value in PNB;rewrite fact_rename in PNB;cbn [map rename_term] in PNB.
 pose proof (push 2 (syntax_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite body_rename in PHA;unfold sort in PHA;rewrite ArithmeticArgumentPruning.unary_rename in PHA.
 pose proof (push 2 (syntax_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite body_rename in PHB;unfold ext in PHB;rewrite binary_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 2 (syntax_bound P) G _ HT) as PHT;unfold raise in PHT;rewrite point_rename in PHT;unfold ext in PHT;rewrite binary_rename in PHT;cbn [rename_term] in PHT.
 pose proof (push 2 (syntax_bound P) G _ QL) as PQL;unfold raise in PQL;rewrite fits_rename,lam_heads_rename in PQL.
 pose proof (push 2 (syntax_bound P) G _ QP) as PQP;unfold raise in PQP;rewrite fits_rename,pi_heads_rename,ArithmeticTypedSourceProductGrade.ceiling_rename in PQP.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR]. unfold raise;rewrite packet_rename;unfold lam,pi;rewrite !binary_rename.
 eapply pack;eapply (lambda_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));
 [relax PM|relax PNA|relax PNB|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|
 relax PHA| |relax PHT|relax PQL|eapply lower_pi;[eapply and_left;apply here|relax PQP]].
 unfold sort in PHB;rewrite ArithmeticArgumentPruning.unary_rename in PHB;relax PHB.
Defined.

Theorem construct G P n D A B t U V u da ia db ib dt it K e j h hv a av b bv
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (HA:derives G (body P n D A (sort a) U da ia))
 (HB:derives G (body P (Succ n) (ext D U) B (sort b) V db ib))
 (HT:derives G (point P (Succ n) (ext D U) t B u K dt it e j h hv))
 (QL:derives G (fits (normal_bound P) (lam_heads n D A t U V u da dt ia it)))
 (QP:derives G (fits (normal_bound P) (pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b))))
 (QN:derives G (Le (head_limit (Succ av)) (syntax_bound P)))
 (QM:derives G (fits (syntax_bound P) [invoke Maximum [Succ av;bv;Succ av];invoke Maximum [Succ av;bv;bv]])):
 derives G (packet P n D (lam A t) (pi A B)).
Proof.
 eapply assembled;[exact M|exact NA|exact NB|exact HA|exact HB|exact HT|exact QL|exact QP|].
 eapply ArithmeticTypedSourceProductGrade.construct;[exact (original_model _ _ M)|exact NA|exact NB|exact QN|head_bound QM|head_bound QM].
Qed.
End ArithmeticTypedSourceLambda.
Print Assumptions ArithmeticTypedSourceLambda.construct.
