(** Build the paired singleton environment from the raw argument and its
    actual readback. Identify the codomain output with the source rule's
    original substitution, retaining its two distinct input environments. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExport ArithmeticJointReadbackOutputPackage
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackResources
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackUniformApplication ArithmeticReadbackWitness
 ArithmeticRelativeModelCarrier ArithmeticTypedSourceTransfer ArithmeticHereditaryFacts ArithmeticHereditaryProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationReadback ArithmeticRawReadbackPackage
 ArithmeticRawSingleModelSyntax ArithmeticRawSingleModels ArithmeticHereditaryCarrier ArithmeticJointReadbackReplacementInput
 ArithmeticJointReadbackUniformReplacement ArithmeticElementaryReadbackNaturality ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceClassifierReadback ArithmeticEnvironmentQuotationModels
 ArithmeticConstructedSingleReadback ArithmeticSingleReadbackOutput ArithmeticSingleReadbackInput ArithmeticNormalEnvironmentBounds
 ArithmeticHereditaryConstructors ArithmeticEnvironmentReadbackProgram.
Module ArithmeticTypedSourceSingletonReadback.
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
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.



Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module C:=ArithmeticTypedSourceClassifierReadback.ArithmeticTypedSourceClassifierReadback.
Module F:=ArithmeticElementaryReadbackNaturality.ArithmeticElementaryReadbackNaturality.
Module E:=ArithmeticEnvironmentQuotationModels.ArithmeticEnvironmentQuotationModels.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module S:=ArithmeticSingleReadbackOutput.ArithmeticSingleReadbackOutput.
Definition worker P op xs:=ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) op xs.
Definition raw P op xs:=fact (syntax_table P) (Succ (syntax_bound P)) op xs.
Definition heads n I u arg:=[J.query J.Push [Zero;n;u;ext I u];J.query J.Push [Zero;n;arg;ext I arg];
 J.query J.EnvScope [n;Succ n;ext I u];J.query J.EnvScope [n;Succ n;ext I arg]].
Definition grade P:=E.read_size (normal_bound P).
Definition env P:=E.env_size (normal_bound P) (entry_bound P).
Definition original P:=F.original (syntax_bound P) (grade P) (worker_bound P) (worker_bound P) (env P).
Definition normal_target P:=F.normal (syntax_bound P) (grade P) (worker_bound P) (worker_bound P) (env P).
Definition raw_target P:=F.raw (syntax_bound P) (grade P) (worker_bound P) (worker_bound P) (env P).
Definition covers P Q:=And (A.covering Q (original P) (normal_target P)) (And (Le (syntax_bound P) (original P)) (Le (worker_bound P) (raw_target P))).
Lemma covers_rename P Q f : rename_formula f (covers P Q)=covers (rename_parameters f P) (rename_parameters f Q).
Proof. unfold covers,original,normal_target,raw_target,grade,env;cbn [rename_formula].
 rewrite A.covering_rename,!F.original_rename,F.normal_rename,F.raw_rename,!E.read_size_rename,!E.env_size_rename;reflexivity. Qed.
Definition data P Q r n I u t s arg c T v:=And (conditions P) (And (covers P Q)
 (And (C.source (syntax_bound P) (syntax_table P) (worker_bound P) (worker_table P) n I u t s)
 (And (read P (Succ n) t c T) (And (worker P J.EnvScope [n;Succ n;ext I u])
 (And (worker P J.EnvScope [n;Succ n;ext I arg]) (worker P J.Replace [r;n;ext I arg;T;v])))))).
Lemma data_rename P Q r n I u t s arg c T v f : rename_formula f (data P Q r n I u t s arg c T v)=
 data (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f n) (rename_term f I) (rename_term f u)
 (rename_term f t) (rename_term f s) (rename_term f arg) (rename_term f c) (rename_term f T) (rename_term f v).
Proof. unfold data,worker,ext;cbn [rename_formula];rewrite conditions_rename,covers_rename,C.source_rename,read_rename,!ArithmeticHereditaryFacts.fact_rename.
 cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Definition after_pair G P Q r n I u t s arg c T v U K (H:derives G (data P Q r n I u t s arg c T v))
 (PAIR:derives G (S.point (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (entry_bound P) n (ext I u) (ext I arg) U K)):
 derives G (A.readable Q n s v).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as HC;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as HS;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as RT;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as ER;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as EN;pose proof (and_right _ _ _ H5) as RP.
 pose proof (and_left _ _ _ PAIR) as MU;pose proof (and_right _ _ _ PAIR) as P1.
 pose proof (and_left _ _ _ P1) as MK;pose proof (and_right _ _ _ P1) as RK.
 eapply (C.classifier G Q (syntax_bound P) (grade P) (worker_bound P) (worker_bound P) (env P) (syntax_table P) U (worker_table P) (worker_table P) K r n I u t s c T v (grade P) (ext I arg) (syntax_bound P) (syntax_table P) (worker_bound P) (worker_table P)).
 - eapply and_left;exact HC.
 - eapply and_left;eapply and_right;exact HC.
 - do 2 eapply and_right;exact HC.
 - exact HS.
 - apply and_intro;[|apply and_intro;[exact (worker_model _ _ MP)|apply and_intro;[exact MK|apply and_intro;[exact EN|apply and_intro;[exact RP|exact RK]]]]].
   apply and_intro;[exact (original_model _ _ MP)|apply and_intro;[exact MU|apply and_intro;[exact (worker_model _ _ MP)|apply and_intro;[exact ER|]]]].
   eapply ArithmeticRelativeModelCarrier.two_model_fact;[apply ArithmeticSingleReadbackInput.quotation_cover|apply reflexive|
    exact (original_model _ _ MP)|exact (original_model _ _ MP)|exact (normal_model _ _ MP)|exact MU|exact RT].
Defined.
Definition with_pushes G P Q r n I u t s arg d c T v (D0:derives G (data P Q r n I u t s arg c T v))
 (PR:derives G (worker P J.Push [Zero;n;u;ext I u])) (PX:derives G (worker P J.Push [Zero;n;arg;ext I arg]))
 (RD:derives G (read P n u d arg)):derives G (A.readable Q n s v).
Proof.
 pose proof (and_left _ _ _ D0) as MP.
 assert (BC:derives G (ArithmeticNormalEnvironmentBounds.cover (syntax_bound P) (normal_bound P) (worker_bound P) (entry_bound P) (worker_bound P))).
 { apply and_intro;[eapply and_left;exact (capacities _ _ MP)|eapply ArithmeticNormalEnvironmentBounds.lower;[exact (capacities _ _ MP)|apply extend_left]]. }
 pose proof (ArithmeticConstructedSingleReadback.construct G (syntax_bound P) (normal_bound P) (worker_bound P) (entry_bound P)
 (syntax_table P) (normal_table P) (entry_table P) (worker_table P) n u arg d (ext I u) (ext I arg)
 (original_model _ _ MP) (normal_model _ _ MP) (entry_model _ _ MP) (worker_model _ _ MP) BC PR PX RD) as EX.
 pose proof (push 2 (E.cap (normal_bound P) (entry_bound P)) G _ D0) as PD;unfold raise in PD;rewrite data_rename in PD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite A.readable_rename.
 eapply after_pair;[relax PD|]. unfold ext;rewrite <-!binary_rename;apply here.
Defined.
Theorem classifier G P Q r n I u t s arg d c T v (M:derives G (conditions P)) (COV:derives G (covers P Q))
 (SI:derives G (raw P Scope [Succ n;t])) (OU:derives G (raw P Substitute [Zero;u;t;s]))
 (SU:derives G (raw P Scope [n;u])) (SX:derives G (raw P Scope [n;arg]))
 (ID:derives G (worker P J.Identity [n;I])) (ES:derives G (worker P J.EnvScope [n;n;I]))
 (H:derives G (ArithmeticTypedSourceLeafPackets.fits (worker_bound P) (heads n I u arg)))
 (RD:derives G (read P n u d arg)) (RT:derives G (read P (Succ n) t c T))
 (RP:derives G (worker P J.Replace [r;n;ext I arg;T;v])):derives G (A.readable Q n s v).
Proof.
 pose proof (worker_model _ _ M) as MW.
 eapply (with_pushes G P Q r n I u t s arg d c T v);[|eapply ArithmeticHereditaryConstructors.push_zero;[exact MW|exact ID|ArithmeticTypedSourceLeafPackets.head_bound H]
 |eapply ArithmeticHereditaryConstructors.push_zero;[exact MW|exact ID|ArithmeticTypedSourceLeafPackets.head_bound H]|exact RD].
 apply and_intro;[exact M|apply and_intro;[exact COV|apply and_intro]].
 - apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact MW|apply and_intro;[exact ID|apply and_intro;assumption]]].
 - apply and_intro;[exact RT|apply and_intro;[|apply and_intro;[|exact RP]]];
   eapply ArithmeticHereditaryConstructors.scope_extension;[exact MW|exact ES|exact SU|ArithmeticTypedSourceLeafPackets.head_bound H|
    exact MW|exact ES|exact SX|ArithmeticTypedSourceLeafPackets.head_bound H].
Qed.
End ArithmeticTypedSourceSingletonReadback.
Print Assumptions ArithmeticTypedSourceSingletonReadback.classifier.
