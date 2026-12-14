(** Expose the normalized product classifier in a typed packet at the original relative grades. *)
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
Module ArithmeticTypedSourceProductTyping.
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
Module J:=ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Module K:=ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Module N:=ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition components P n D U V z a av b bv:=And (nat_value P a av) (And (nat_value P b bv)
 (And (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;z])
 (And (normal P n U) (And (normal P (Succ n) V)
 (And (typing P n D U (sort a)) (typing P (Succ n) (ext D U) V (sort b))))))).
Definition graded P n D U V z:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (bound P)
 (components (up_parameters 4 P) (up 4 n) (up 4 D) (up 4 U) (up 4 V) (up 4 z) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma components_rename P n D U V z a av b bv f : rename_formula f (components P n D U V z a av b bv)=components (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f U) (rename_term f V) (rename_term f z) (rename_term f a) (rename_term f av) (rename_term f b) (rename_term f bv).
Proof. unfold components,nat_value,sort,ext;cbn [rename_formula];rewrite !fact_rename,!normal_rename,!typing_rename,binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma components_subst P n D U V z a av b bv f : subst_formula f (components P n D U V z a av b bv)=components (subst_parameters f P)
 (subst_term f n) (subst_term f D) (subst_term f U) (subst_term f V) (subst_term f z) (subst_term f a) (subst_term f av) (subst_term f b) (subst_term f bv).
Proof. unfold components,nat_value;cbn [subst_formula];rewrite !fact_subst,!normal_subst,!typing_subst;reflexivity. Qed.
Lemma graded_rename P n D U V z f : rename_formula f (graded P n D U V z)=graded (rename_parameters f P)
 (rename_term f n) (rename_term f D) (rename_term f U) (rename_term f V) (rename_term f z).
Proof. unfold graded;rewrite block_rename,components_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition pack G P n D U V z a av b bv (H:derives G (components P n D U V z a av b bv)):derives G (graded P n D U V z).
Proof.
 pose proof (and_left _ _ _ H) as FA;pose proof (and_left _ _ _ (and_right _ _ _ H)) as FB.
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>bv|1=>b|2=>av|_=>a end)).
 - intros [|[|[|[|i]]]] Hi;try lia. all: eapply transitive;[apply reflects;first
 [exact (field_bound _ _ _ _ _ 0 FA)|exact (field_bound _ _ _ _ _ 1 FA)|exact (field_bound _ _ _ _ _ 0 FB)|exact (field_bound _ _ _ _ _ 1 FB)]|apply extend_left].
 - rewrite components_subst,parameters_assign,!assign_up;exact H.
Defined.
Definition normal_children G P n U V (M:derives G (conditions P)) (N:derives G (normal P n (pi U V))):
 derives G (And (normal P n U) (normal P (Succ n) V)).
Proof.
 pose proof (normal_model _ _ M) as MN.
 exact (ArithmeticNormalViews.node_children _ PiNode _ _ _ _ _ _ _ _ MN
   (ArithmeticNormalAtomicView.normal_atomic _ TPi _ _ _ _ _ _ _ ltac:(discriminate) MN N)).
Defined.
Theorem expose G P n D U V g v (M:derives G (conditions P)) (N:derives G (normal P n (pi U V)))
 (NG:derives G (nat_value P g v)) (TY:derives G (typing P n D (pi U V) (sort g))):
 derives G (graded P n D U V v).
Proof.
 pose proof (normal_model _ _ M) as MN. pose proof (original_model _ _ M) as MR.
 pose proof (normal_children _ _ _ _ _ M N) as NP;pose proof (and_left _ _ _ NP) as NU;pose proof (and_right _ _ _ NP) as NV.
 pose proof (push 12 (normal_bound P) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [map rename_term] in PMN.
 pose proof (push 12 (normal_bound P) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (push 12 (normal_bound P) G _ NG) as PNG;unfold raise in PNG;unfold nat_value in PNG;rewrite fact_rename in PNG;cbn [map rename_term] in PNG.
 pose proof (push 12 (normal_bound P) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU.
 pose proof (push 12 (normal_bound P) G _ NV) as PNV;unfold raise in PNV;rewrite normal_rename in PNV;cbn [map rename_term] in PNV.

 eapply J.run;[|exact (ArithmeticTypingInversion.typing_invert _ TPi _ _ _ _ _ n D (pair_term U V) (sort g) MN TY)].
 split;[|exact tt]. unfold J.branch,raise;rewrite graded_rename.
 match goal with |-derives ?C _=>
 pose proof (K.argument C typing_product _ _ _ _ (slot Typing) [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)] [n;D;pi U V;sort g] 0 eq_refl (here _ _)) as EN;
 pose proof (K.argument C typing_product _ _ _ _ (slot Typing) [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)] [n;D;pi U V;sort g] 1 eq_refl (here _ _)) as ED;
 pose proof (K.argument C typing_product _ _ _ _ (slot Typing) [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)] [n;D;pi U V;sort g] 2 eq_refl (here _ _)) as EU;
 pose proof (K.argument C typing_product _ _ _ _ (slot Typing) [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)] [n;D;pi U V;sort g] 3 eq_refl (here _ _)) as EG;
 pose proof (K.recursive_premise C typing_product _ _ _ _ _ 0 (slot Typing) [Var 0;Var 1;Var 2;sort (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as TA;
 pose proof (K.recursive_premise C typing_product _ _ _ _ _ 1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as RA;
 pose proof (K.recursive_premise C typing_product _ _ _ _ _ 2 (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 3;sort (Var 8)] ltac:(cbn;lia) eq_refl (here _ _)) as TB;
 pose proof (K.external_premise C typing_product _ _ _ _ _ 0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as NA;
 pose proof (K.external_premise C typing_product _ _ _ _ _ 1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) as NB;
 pose proof (K.external_premise C typing_product _ _ _ _ _ 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as NC;
 pose proof (K.external_premise C typing_product _ _ _ _ _ 3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as MX end.

 cbn [nth] in EN,ED,EU,EG;unfold pi,up in EU;unfold sort,up in EG;rewrite binary_rename in EU;rewrite ArithmeticArgumentPruning.unary_rename in EG.
 pose proof (binary_first _ _ _ _ _ _ EU) as E1;pose proof (binary_second _ _ _ _ _ _ EU) as E2.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ EG) as EC.
 match goal with |-derives ?C _=>assert (ER:derives C (Eq (up 12 U) (Var 4))) end.
 { eapply (ArithmeticNormalReadIdentity.readback_identity _ true);[relax PMN|relax PNU|eapply ArithmeticFactTransport.transport;[|exact RA]].
   split;[exact EN|split;[exact E1|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (EZ:derives C (Eq (Var 11) (up 12 v))) end.
 { eapply ArithmeticNaturalFunctionality.natural_unique;[relax PMR|eapply ArithmeticFactTransport.transport;[|exact NC]|relax PNG].
   split;[exact EC|split;[apply eq_reflexivity|exact tt]]. }
 eapply (pack _ _ _ _ _ _ _ (Var 6) (Var 7) (Var 8) (Var 9)).
 apply and_intro;[exact NA|apply and_intro;[exact NB|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact MX]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EZ|exact tt]]].
 - apply and_intro;[relax PNU|apply and_intro;[relax PNV|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|exact TA]. split;[exact EN|split;[exact ED|split;[exact E1|split;[apply eq_reflexivity|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact TB]. split;[apply successor;exact EN|split;[apply binary_equal;[exact ED|apply symmetry;exact ER]|
     split;[exact E2|split;[apply eq_reflexivity|exact tt]]]].
Qed.
End ArithmeticTypedSourceProductTyping.
Print Assumptions ArithmeticTypedSourceProductTyping.expose.
