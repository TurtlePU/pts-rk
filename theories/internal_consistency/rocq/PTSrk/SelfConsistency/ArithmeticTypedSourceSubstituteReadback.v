(** A successful zero-cutoff SubstituteForm reads back the original source
    substitution. Construct the small identity and both paired singleton
    environments, retaining a bound on the identity before enlarging tables. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstitutionExposure
 ArithmeticVariableListBounds ArithmeticElementaryIdentityModels ArithmeticIdentityModelSyntax ArithmeticIdentityEnvironmentSyntax
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticHereditaryCarrier
 ArithmeticTypedSourceLambda ArithmeticTypedSourceLeafPackets.
Module ArithmeticTypedSourceSubstituteReadback.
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




Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition limit:=ArithmeticVariableListBounds.limit.
Definition scoped P K n:=BEx K (And (ArithmeticHereditaryFacts.fact (shift_term (worker_table P)) (Succ (shift_term (worker_bound P))) J.Identity [shift_term n;Var 0])
 (ArithmeticHereditaryFacts.fact (shift_term (worker_table P)) (Succ (shift_term (worker_bound P))) J.EnvScope [shift_term n;shift_term n;Var 0])).
Lemma scoped_rename P K n f : rename_formula f (scoped P K n)=scoped (rename_parameters f P) (rename_term f K) (rename_term f n).
Proof. unfold scoped,BEx,S.worker;cbn [rename_formula];rewrite !ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition at_identity G P B n R T (M:derives G (conditions P))
 (BO:derives G (Le B (syntax_bound P))) (BW:derives G (Le B (worker_bound P)))
 (H:derives G (ArithmeticIdentityModelSyntax.point B R T n)):derives G (scoped P B n).
Proof.
 pose proof (and_left _ _ _ H) as MR;pose proof (and_left _ _ _ (and_right _ _ _ H)) as MT.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S BO) as PO;pose proof (renaming _ _ Datatypes.S BW) as PW.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR;cbn [rename_term] in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT;cbn [rename_term] in PT.
 eapply ex_elim;[exact (and_right _ _ _ (and_right _ _ _ H))|];unfold shift_formula;rewrite scoped_rename.
 apply (ex_intro _ _ (Var 0));unfold inst,scoped,BEx;cbn [subst_formula subst_term replace_zero];
 unfold S.worker,ArithmeticHereditaryFacts.fact;rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|apply and_intro];
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [relax PW|relax PO|relax PR|exact (original_model _ _ (under _ _ _ PM))|relax PT|exact (worker_model _ _ (under _ _ _ PM))|eapply and_left;eapply and_right;apply here|
 relax PW|relax PO|relax PR|exact (original_model _ _ (under _ _ _ PM))|relax PT|exact (worker_model _ _ (under _ _ _ PM))|do 2 eapply and_right;apply here].
Defined.
Definition identity G P n (M:derives G (conditions P))
 (BO:derives G (Le (limit n) (syntax_bound P))) (BW:derives G (Le (limit n) (worker_bound P))):
 derives G (scoped P (limit n) n).
Proof.
 pose (B:=limit n).
 pose proof (push 2 (ArithmeticFiniteSetActions.capacity (Succ B)) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticFiniteSetActions.capacity (Succ B)) G _ BO) as PO.
 pose proof (push 2 (ArithmeticFiniteSetActions.capacity (Succ B)) G _ BW) as PW.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticElementaryIdentityModels.elementary G n)].
 unfold raise;rewrite scoped_rename;eapply at_identity;[relax PM|relax PO|relax PW|apply here].
Defined.
Definition scope_heads n u arg t:=[invoke Scope [n;u];invoke Scope [n;arg];invoke Scope [Succ n;t]].
Lemma scope_heads_rename n u arg t f:map (rename_term f) (scope_heads n u arg t)=scope_heads (rename_term f n) (rename_term f u) (rename_term f arg) (rename_term f t).
Proof. unfold scope_heads;cbn [map];rewrite !invoke_rename;reflexivity. Qed.
Lemma heads_rename n I u arg f:map (rename_term f) (S.heads n I u arg)=S.heads (rename_term f n) (rename_term f I) (rename_term f u) (rename_term f arg).
Proof. unfold S.heads,J.query,ext;cbn [map];rewrite !invoke_rename;cbn [map];rewrite !binary_rename;reflexivity. Qed.
Definition lower_heads G W n I B u arg (BI:derives G (Le I B)) (H:derives G (L.fits W (S.heads n B u arg))):
 derives G (L.fits W (S.heads n I u arg)).
Proof. cbn [S.heads L.fits];repeat apply and_intro;try apply eq_reflexivity.
 - eapply transitive with (J.query J.Push [Zero;n;u;ext B u]);[repeat first [apply reflexive|exact BI|apply pair_monotone]|L.head_bound H].
 - eapply transitive with (J.query J.Push [Zero;n;arg;ext B arg]);[repeat first [apply reflexive|exact BI|apply pair_monotone]|L.head_bound H].
 - eapply transitive with (J.query J.EnvScope [n;Succ n;ext B u]);[repeat first [apply reflexive|exact BI|apply pair_monotone]|L.head_bound H].
 - eapply transitive with (J.query J.EnvScope [n;Succ n;ext B arg]);[repeat first [apply reflexive|exact BI|apply pair_monotone]|L.head_bound H].
Defined.
Definition input P Q W R r n u t s arg d c T v:=And (conditions P) (And (S.covers P Q)
 (And (model W R (Succ W)) (And (Le W (syntax_bound P)) (And (fact R (Succ W) Substitute [Zero;u;t;s])
 (And (L.fits (syntax_bound P) (scope_heads n u arg t)) (And (L.fits (worker_bound P) (S.heads n (limit n) u arg))
 (And (read P n u d arg) (And (read P (Succ n) t c T) (S.worker P J.SubstituteForm [r;Zero;n;T;arg;v]))))))))).
Lemma input_rename P Q W R r n u t s arg d c T v f:rename_formula f (input P Q W R r n u t s arg d c T v)=
 input (rename_parameters f P) (rename_parameters f Q) (rename_term f W) (rename_term f R) (rename_term f r) (rename_term f n) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f arg) (rename_term f d) (rename_term f c) (rename_term f T) (rename_term f v).
Proof. unfold input,S.worker,limit;cbn [rename_formula];rewrite conditions_rename,S.covers_rename,model_rename,fact_rename,!ArithmeticTypedSourceLambda.fits_rename,scope_heads_rename,heads_rename,ArithmeticVariableListBounds.limit_rename,!read_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition selected G P Q W R r n u t s arg d c T v I
 (H:derives G (input P Q W R r n u t s arg d c T v)) (BI:derives G (Le I (limit n)))
 (ID:derives G (S.worker P J.Identity [n;I])) (ES:derives G (S.worker P J.EnvScope [n;n;I])):derives G (A.readable Q n s v).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as C;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MR;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BO;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as SU;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as HS;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as HW;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as RD;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as RT;pose proof (and_right _ _ _ H8) as SF.
 pose proof (original_model _ _ MP) as MO;pose proof (normal_model _ _ MP) as MN;pose proof (worker_model _ _ MP) as MW.
 eapply (S.classifier G P Q r n I u t s arg d c T v);[exact MP|exact C| | | | |exact ID|exact ES|eapply lower_heads;[exact BI|exact HW]|exact RD|exact RT|].
 - eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.NormalRead false);[apply reflexive|exact MO|exact MO|exact MN|exact RT|L.head_bound HS].
 - eapply ArithmeticModelCarrier.original_fact;[exact BO|exact MR|exact MO|exact SU].
 - eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.NormalRead false);[apply reflexive|exact MO|exact MO|exact MN|exact RD|L.head_bound HS].
 - eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.NormalRead true);[apply reflexive|exact MO|exact MO|exact MN|exact RD|L.head_bound HS].
 - eapply ArithmeticTypedSourceSubstitutionExposure.replace;[exact MO|exact MW|exact ID|exact SF].
Defined.
Theorem classifier G P Q W R r n u t s arg d c T v (H:derives G (input P Q W R r n u t s arg d c T v))
 (BO:derives G (Le (limit n) (syntax_bound P))) (BW:derives G (Le (limit n) (worker_bound P))):derives G (A.readable Q n s v).
Proof.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_rename in PH.
 eapply ex_elim;[exact (identity G P n (and_left _ _ _ H) BO BW)|].
 unfold shift_formula;rewrite A.readable_rename;eapply selected;[relax PH|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Qed.
End ArithmeticTypedSourceSubstituteReadback.
Print Assumptions ArithmeticTypedSourceSubstituteReadback.classifier.
