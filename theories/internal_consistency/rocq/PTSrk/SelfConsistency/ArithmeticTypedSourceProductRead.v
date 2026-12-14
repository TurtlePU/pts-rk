(** Readback of a literal source product exposes both child reads and the two original binder scopes. *)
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
Module ArithmeticTypedSourceProductRead.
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
Definition parts P n A B T U V a b:=And (Eq (pi U V) T) (And (read P n A a U) (read P (Succ n) B b V)).
Definition exposed P n A B T:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (normal_bound P)
 (parts (up_parameters 4 P) (up 4 n) (up 4 A) (up 4 B) (up 4 T) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma parts_rename P n A B T U V a b f : rename_formula f (parts P n A B T U V a b)=parts (rename_parameters f P)
 (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f T) (rename_term f U) (rename_term f V) (rename_term f a) (rename_term f b).
Proof. unfold parts,pi;cbn [rename_formula];rewrite binary_rename,!read_rename;reflexivity. Qed.
Lemma parts_subst P n A B T U V a b f : subst_formula f (parts P n A B T U V a b)=parts (subst_parameters f P)
 (subst_term f n) (subst_term f A) (subst_term f B) (subst_term f T) (subst_term f U) (subst_term f V) (subst_term f a) (subst_term f b).
Proof. unfold parts;cbn [subst_formula];rewrite !read_subst;reflexivity. Qed.
Lemma exposed_rename P n A B T f : rename_formula f (exposed P n A B T)=exposed (rename_parameters f P) (rename_term f n) (rename_term f A) (rename_term f B) (rename_term f T).
Proof. unfold exposed;rewrite block_rename,parts_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition pack G P n A B T U V a b (E:derives G (Eq (pi U V) T)) (RA:derives G (read P n A a U))
 (RB:derives G (read P (Succ n) B b V)):derives G (exposed P n A B T).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>b|1=>a|2=>V|_=>U end)).
 - intros [|[|[|[|z]]]] Hz;try lia;apply reflects;first
 [exact (field_bound _ _ _ _ _ 2 RB)|exact (field_bound _ _ _ _ _ 2 RA)|exact (field_bound _ _ _ _ _ 3 RB)|exact (field_bound _ _ _ _ _ 3 RA)].
 - rewrite parts_subst,parameters_assign,!assign_up;apply and_intro;[exact E|apply and_intro;assumption].
Defined.
Definition atomic G P n A B d T (M:derives G (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P)
 (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))))
 (H:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ReadA [n;pi A B;d;T])):
 derives G (exposed P n A B T).
Proof.
 eapply J.run;[|exact (ArithmeticNormalizedInversion.atomic_invert _ TPi _ _ _ _ _ n (pair_term A B) d T M H)].
 split;[|exact tt]. unfold J.branch,raise;rewrite exposed_rename.
 match goal with |-derives ?C _=>
 pose proof (K.argument C read_product _ _ _ _ (slot ReadA) (N.arguments PiNode) [n;pi A B;d;T] 0 eq_refl (here _ _)) as EN;
 pose proof (K.argument C read_product _ _ _ _ (slot ReadA) (N.arguments PiNode) [n;pi A B;d;T] 1 eq_refl (here _ _)) as EA;
 pose proof (K.argument C read_product _ _ _ _ (slot ReadA) (N.arguments PiNode) [n;pi A B;d;T] 3 eq_refl (here _ _)) as ET;
 pose proof (N.first_premise C PiNode _ _ _ _ _ (here _ _)) as RA;
 pose proof (N.second_premise C PiNode _ _ _ _ _ (here _ _)) as RB end.
 cbn [N.arguments N.certificate_tag ArithmeticBinaryConstructors.tag nth] in EN,EA,ET;unfold up,pi in EA;rewrite binary_rename in EA.
 eapply (pack _ _ _ _ _ _ (Var 5) (Var 6) (Var 3) (Var 4));[exact ET| |].
 - eapply ArithmeticFactTransport.transport;[|exact RA].
   split;[exact EN|split;[exact (binary_first _ _ _ _ _ _ EA)|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact RB].
   split;[apply successor;exact EN|split;[exact (binary_second _ _ _ _ _ _ EA)|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Theorem normal G P n A B d T (M:derives G (ArithmeticNormalizedFacts.model (normal_bound P) (syntax_table P)
 (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)))) (H:derives G (read P n (pi A B) d T)):
 derives G (exposed P n A B T).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact M|exact H]. split.
 - pose proof (push 4 (normal_bound P) G _ M) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
   unfold J.branch,raise;rewrite exposed_rename.
   match goal with |-derives ?C _=>
   pose proof (K.argument C read_atomic _ _ _ _ (slot ReadN) (ArithmeticReadbackLambdaCases.arguments false) [n;pi A B;d;T] 0 eq_refl (here _ _)) as EN;
   pose proof (K.argument C read_atomic _ _ _ _ (slot ReadN) (ArithmeticReadbackLambdaCases.arguments false) [n;pi A B;d;T] 1 eq_refl (here _ _)) as EA;
   pose proof (K.argument C read_atomic _ _ _ _ (slot ReadN) (ArithmeticReadbackLambdaCases.arguments false) [n;pi A B;d;T] 3 eq_refl (here _ _)) as ET;
   pose proof (ArithmeticReadbackLambdaCases.child C false _ _ _ _ _ (here _ _)) as RA end.
   cbn [ArithmeticReadbackLambdaCases.arguments nth] in EN,EA,ET;unfold up,pi in EA;rewrite binary_rename in EA.
   eapply atomic;[relax PM|eapply ArithmeticFactTransport.transport;[|exact RA]].
   split;[exact EN|split;[exact EA|split;[apply eq_reflexivity|split;[exact ET|exact tt]]]].
 - split.
   + unfold J.branch;apply false_elim. match goal with |-derives ?C _=>
     pose proof (K.argument C read_lambda _ _ _ _ (slot ReadN) (N.arguments LamNode) [n;pi A B;d;T] 1 eq_refl (here _ _)) as EA end.
     cbn [N.arguments N.certificate_tag ArithmeticBinaryConstructors.tag nth] in EA;unfold pi,up in EA;rewrite binary_rename in EA.
     eapply (ArithmeticTreeDeductions.unary_distinct _ TLam TPi);[discriminate|exact EA].
   + split;[|exact tt].
     pose proof (push 6 (normal_bound P) G _ M) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
     unfold J.branch;apply false_elim. match goal with |-derives ?C _=>
     pose proof (K.argument C read_expand _ _ _ _ (slot ReadN) (ArithmeticReadbackLambdaCases.arguments true) [n;pi A B;d;T] 1 eq_refl (here _ _)) as EA;
     pose proof (ArithmeticReadbackLambdaCases.child C true _ _ _ _ _ (here _ _)) as RW end.
     cbn [ArithmeticReadbackLambdaCases.arguments nth] in EA;unfold pi,up in EA;rewrite binary_rename in EA.
     eapply (ArithmeticNormalizedInversion.weak_invert _ TPi);[relax PM|eapply ArithmeticFactTransport.transport;[|exact RW]].
     split;[apply eq_reflexivity|split;[exact EA|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Qed.
End ArithmeticTypedSourceProductRead.
Print Assumptions ArithmeticTypedSourceProductRead.normal.
