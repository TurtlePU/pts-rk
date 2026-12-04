(** Expose the normalized function product and align the independently checked argument using two actual source premise packets. *)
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
Module ArithmeticTypedSourceImageApplication.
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
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import I.
Definition values P n D f u A B F X df fi du ui z U V m s a av b bv:=And (read P n A m U) (And (read P (Succ n) B s V)
 (And (image P n D f (pi U V) F df fi) (And (image P n D u U X du ui)
 (ArithmeticTypedSourceProductTyping.components P n D U V z a av b bv)))).
Definition inputs P n D f u A B F X df fi du ui z:=ArithmeticBoundedQuantifierBlocks.exists_block 8 (bound P)
 (values (up_parameters 8 P) (up 8 n) (up 8 D) (up 8 f) (up 8 u) (up 8 A) (up 8 B) (up 8 F) (up 8 X)
 (up 8 df) (up 8 fi) (up 8 du) (up 8 ui) (up 8 z) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma values_rename P n D f u A B F X df fi du ui z U V m s a av b bv rho : rename_formula rho (values P n D f u A B F X df fi du ui z U V m s a av b bv)=values (rename_parameters rho P)
 (rename_term rho n) (rename_term rho D) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho B) (rename_term rho F) (rename_term rho X) (rename_term rho df) (rename_term rho fi) (rename_term rho du) (rename_term rho ui) (rename_term rho z) (rename_term rho U) (rename_term rho V) (rename_term rho m) (rename_term rho s) (rename_term rho a) (rename_term rho av) (rename_term rho b) (rename_term rho bv).
Proof. unfold values,pi;cbn [rename_formula];rewrite !read_rename,!image_rename,ArithmeticTypedSourceProductTyping.components_rename,binary_rename;reflexivity. Qed.
Lemma values_subst P n D f u A B F X df fi du ui z U V m s a av b bv rho : subst_formula rho (values P n D f u A B F X df fi du ui z U V m s a av b bv)=values (subst_parameters rho P)
 (subst_term rho n) (subst_term rho D) (subst_term rho f) (subst_term rho u) (subst_term rho A) (subst_term rho B) (subst_term rho F) (subst_term rho X) (subst_term rho df) (subst_term rho fi) (subst_term rho du) (subst_term rho ui) (subst_term rho z) (subst_term rho U) (subst_term rho V) (subst_term rho m) (subst_term rho s) (subst_term rho a) (subst_term rho av) (subst_term rho b) (subst_term rho bv).
Proof. unfold values,pi;cbn [subst_formula];rewrite !read_subst,!image_subst,ArithmeticTypedSourceProductTyping.components_subst;reflexivity. Qed.
Lemma inputs_rename P n D f u A B F X df fi du ui z rho : rename_formula rho (inputs P n D f u A B F X df fi du ui z)=inputs (rename_parameters rho P)
 (rename_term rho n) (rename_term rho D) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho B) (rename_term rho F) (rename_term rho X) (rename_term rho df) (rename_term rho fi) (rename_term rho du) (rename_term rho ui) (rename_term rho z).
Proof. unfold inputs;rewrite block_rename,values_rename,up_parameters_rename,!up_rename;reflexivity. Qed.

Definition pack G P n D f u A B F X df fi du ui z U V m s a av b bv
 (C:derives G (values P n D f u A B F X df fi du ui z U V m s a av b bv)):derives G (inputs P n D f u A B F X df fi du ui z).
Proof.
 pose proof (and_left _ _ _ C) as RA;pose proof (and_left _ _ _ (and_right _ _ _ C)) as RB.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C)))) as H.
 pose proof (and_left _ _ _ H) as NA;pose proof (and_left _ _ _ (and_right _ _ _ H)) as NB.
 eapply (ArithmeticWitnessAssignments.witnesses _ 8 _ _ (fun i=>match i with 0=>bv|1=>b|2=>av|3=>a|4=>s|5=>m|6=>V|_=>U end)).
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try lia.
   all: first [exact (read_bound _ _ _ _ _ _ 2 RA)|exact (read_bound _ _ _ _ _ _ 2 RB)|exact (read_bound _ _ _ _ _ _ 3 RA)|exact (read_bound _ _ _ _ _ _ 3 RB)|
    (eapply transitive;[apply reflects;first [exact (field_bound _ _ _ _ _ 0 NA)|exact (field_bound _ _ _ _ _ 1 NA)|exact (field_bound _ _ _ _ _ 0 NB)|exact (field_bound _ _ _ _ _ 1 NB)]|apply extend_left])].
 - rewrite values_subst,parameters_assign,!assign_up;exact C.
Defined.
Definition with_grades G P n D f u A B F X df fi du ui z U V m s
 (RA:derives G (read P n A m U)) (RB:derives G (read P (Succ n) B s V))
 (BF:derives G (image P n D f (pi U V) F df fi)) (BU:derives G (image P n D u U X du ui))
 (GR:derives G (ArithmeticTypedSourceProductTyping.graded P n D U V z)):
 derives G (inputs P n D f u A B F X df fi du ui z).
Proof.
 pose proof (push 4 (bound P) G _ RA) as PRA;unfold raise in PRA;rewrite read_rename in PRA;cbn [map rename_term] in PRA.
 pose proof (push 4 (bound P) G _ RB) as PRB;unfold raise in PRB;rewrite read_rename in PRB;cbn [map rename_term] in PRB.
 pose proof (push 4 (bound P) G _ BF) as PBF;unfold raise in PBF;rewrite image_rename in PBF;cbn [map rename_term] in PBF;unfold pi in PBF;rewrite binary_rename in PBF.
 pose proof (push 4 (bound P) G _ BU) as PBU;unfold raise in PBU;rewrite image_rename in PBU;cbn [map rename_term] in PBU.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR];unfold raise;rewrite inputs_rename.
 eapply pack;apply and_intro;[apply under;exact PRA|apply and_intro;[apply under;exact PRB|apply and_intro;[apply under;exact PBF|apply and_intro;[apply under;exact PBU|apply here]]]].
Defined.
Definition with_values G P n D f u A B F X T dt di m s g z K e j h v df fi U V da db
 (M:derives G (conditions P))
 (PF:derives G (point P n D f (pi A B) F T df fi m s g z))
 (PU:derives G (point P n D u A X K dt di e j h v))
 (C:derives G (ArithmeticTypedSourceProductRead.parts P n A B T U V da db)):
 derives G (inputs P n D f u A B F X df fi dt di z).
Proof.
 pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ PF) as CF.
 pose proof (and_left _ _ _ C) as ET;pose proof (and_left _ _ _ (and_right _ _ _ C)) as RA;pose proof (and_right _ _ _ (and_right _ _ _ C)) as RB.
 eapply with_grades;[exact RA|exact RB|eapply reclassify;[apply symmetry;exact ET|eapply subject;exact PF]| |].
 - eapply reclassify;[|eapply subject;exact PU]. eapply unique;[exact M|eapply reading;eapply classifier;exact PU|exact RA].
 - eapply ArithmeticTypedSourceProductTyping.expose;[exact M| |eapply and_left;exact PF|].
   + eapply ArithmeticFactTransport.transport;[|exact (normal_value _ _ _ _ _ _ _ _ _ CF)].
     split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact (typed _ _ _ _ _ _ _ _ _ CF)].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Theorem expose G P n D f u A B F X T df fi m s g z K dt di e j h v
 (M:derives G (conditions P)) (PF:derives G (point P n D f (pi A B) F T df fi m s g z))
 (PU:derives G (point P n D u A X K dt di e j h v)):
 derives G (inputs P n D f u A B F X df fi dt di z).
Proof.
 pose proof (push 4 (normal_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;cbn [map rename_term] in PM.
 pose proof (push 4 (normal_bound P) G _ PF) as PPF;unfold raise in PPF;rewrite point_rename in PPF;cbn [map rename_term] in PPF;unfold pi in PPF;rewrite binary_rename in PPF.
 pose proof (push 4 (normal_bound P) G _ PU) as PPU;unfold raise in PPU;rewrite point_rename in PPU;cbn [map rename_term] in PPU.

 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|eapply ArithmeticTypedSourceProductRead.normal;[exact (normal_model _ _ M)|eapply reading;eapply classifier;exact PF]].
 unfold raise;rewrite inputs_rename. eapply with_values;[apply under;exact PM|apply under;exact PPF|apply under;exact PPU|apply here].
Qed.
End ArithmeticTypedSourceImageApplication.
Print Assumptions ArithmeticTypedSourceImageApplication.expose.
