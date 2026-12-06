(** Bounded joint invariant for the original typed and equality judgments. An observation supplies two actual stages and a normalized prefix at the initial stage. Both conclusions use the terminal stage. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
Module ArithmeticSourcePacketWindow.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Module Prefix:=ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Module Images:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module Equal:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module Models:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
(** The first seven ambient fields are the original checker bound, its table, the quantifier bound,
    then the height, space, width and table of the supplied tower. *)
Definition input (a:nat->term):=Models.instance (a 4) (a 5) (a 6) (a 7) (a 8).
Definition output (a:nat->term):=Models.instance (a 9) (a 10) (a 11) (a 12) (a 13).
(** The observed interval has indices i,j and actual digits x,y. The incoming model and
    source checker fit x. The output model contains y in each computational carrier. *)
Definition stage (e a:nat->term):=let i:=a 0 in let j:=a 1 in let x:=a 2 in let y:=a 3 in
 And (ArithmeticTowerSyntax.segment (e 3) (e 4) (e 5) (e 6))
 (And (Le j (e 3)) (And (ArithmeticBoundedDigits.digitF (e 6) (e 5) i x)
 (And (ArithmeticBoundedDigits.digitF (e 6) (e 5) j y)
 (And (Le (e 0) x) (And (Le (syntax_bound (input a)) x)
 (And (Le (normal_bound (input a)) x) (And (Le y (worker_bound (output a)))
 (And (conditions (input a)) (conditions (output a)))))))))).
Definition base (e a:nat->term):=And (stage e a)
 (And (fact (e 1) (Succ (e 0)) Natural [a 16;a 14])
 (Prefix.prefix (e 0) (e 1) (input a) (a 14) (a 17) (a 15))).
Definition want (equal:bool) j (a:nat->term):=Imp
 (Eq (if equal then ej (a 16) (a 17) (a 18) (a 19) (a 20) else tj (a 16) (a 17) (a 18) (a 20)) j)
 (if equal then Equal.equality (output a) (a 14) (a 15) (a 18) (a 19) (a 20)
  else Images.packet (output a) (a 14) (a 15) (a 18) (a 20)).
Definition inspect e c j a:=Imp (Le (Add (a 0) c) (a 1)) (Imp (base e a) (And (want false j a) (want true j a))).
Definition covered (e:nat->term) c j:=ArithmeticBoundedQuantifierBlocks.alls 21 (e 2)
 (inspect (fun i=>up 21 (e i)) (up 21 c) (up 21 j) Var).
Lemma input_rename a f : rename_parameters f (input a)=input (acted f a).
Proof. apply Models.instance_rename. Qed.
Lemma output_rename a f : rename_parameters f (output a)=output (acted f a).
Proof. apply Models.instance_rename. Qed.
Lemma input_subst a s : subst_parameters s (input a)=input (replaced s a).
Proof. apply Models.instance_subst. Qed.
Lemma output_subst a s : subst_parameters s (output a)=output (replaced s a).
Proof. apply Models.instance_subst. Qed.
Lemma stage_rename e a f : rename_formula f (stage e a)=stage (acted f e) (acted f a).
Proof.
 unfold stage;cbn [rename_formula];rewrite ArithmeticTowerRowSyntax.segment_rename,!ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!conditions_rename,input_rename,output_rename.
 unfold input,output,Models.instance;cbn [syntax_bound normal_bound worker_bound];rewrite Models.syntax_limit_rename,Models.normal_limit_rename;reflexivity.
Qed.
Lemma stage_subst e a s : subst_formula s (stage e a)=stage (replaced s e) (replaced s a).
Proof.
 unfold stage;cbn [subst_formula];rewrite ArithmeticTowerRowSyntax.segment_subst,!ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!ArithmeticTypedLiftModelActions.normal_conditions_subst,input_subst,output_subst.
 unfold input,output,Models.instance;cbn [syntax_bound normal_bound worker_bound];rewrite Models.syntax_limit_subst,Models.normal_limit_subst;reflexivity.
Qed.
Lemma base_rename e a f : rename_formula f (base e a)=base (acted f e) (acted f a).
Proof. unfold base;cbn [rename_formula];rewrite stage_rename,fact_rename,Prefix.prefix_rename,input_rename;reflexivity. Qed.
Lemma base_subst e a s : subst_formula s (base e a)=base (replaced s e) (replaced s a).
Proof. unfold base;cbn [subst_formula];rewrite stage_subst,fact_subst,Prefix.prefix_subst,input_subst;reflexivity. Qed.
Lemma inspect_rename e c j a f : rename_formula f (inspect e c j a)=inspect (acted f e) (rename_term f c) (rename_term f j) (acted f a).
Proof. unfold inspect,want;cbn [rename_formula];rewrite base_rename,Images.packet_rename,Equal.equality_rename,output_rename,ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticTypedSourceApplicationRules.ej_rename;reflexivity. Qed.
Lemma inspect_subst e c j a s : subst_formula s (inspect e c j a)=inspect (replaced s e) (subst_term s c) (subst_term s j) (replaced s a).
Proof. unfold inspect,want;cbn [subst_formula];rewrite base_subst,Images.packet_subst,Equal.equality_subst,output_subst;reflexivity. Qed.
Lemma inspect_ext e a x y c j (E:forall z,e z=x z) (K:forall z,z<21->a z=y z):inspect e c j a=inspect x c j y.
Proof. unfold inspect,base,stage,want,input,output;repeat rewrite E;
  repeat match goal with |-context[a ?i]=>rewrite (K i) by lia end;reflexivity. Qed.
Lemma covered_rename e c j f : rename_formula f (covered e c j)=covered (acted f e) (rename_term f c) (rename_term f j).
Proof. unfold covered;rewrite all_block_rename,inspect_rename,!up_rename;f_equal;apply inspect_ext;[intro z;apply up_rename|intro z;intro K;unfold acted;cbn [rename_term];rewrite lift_many_before by lia;reflexivity]. Qed.
Lemma covered_subst e c j s : subst_formula s (covered e c j)=covered (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold covered;rewrite ArithmeticUniversalBlocks.block_subst,inspect_subst,!lifted_up;f_equal;apply inspect_ext;[intro z;apply lifted_up|intro z;intro K;unfold replaced;cbn [subst_term];apply lifts_before;exact K]. Qed.
Definition template:=covered (fun z=>Var (S (S z))) (Var 1) (Var 0).
Lemma template_exact e c j : result template e c j=covered e c j.
Proof. unfold result,template;rewrite covered_subst;reflexivity. Qed.
Theorem template_bounded : bounded template.
Proof.
 apply alls_bounded;unfold inspect,want,base,stage;
 repeat first [apply Prefix.prefix_bounded|apply Images.packet_bounded|apply Equal.equality_bounded|
 apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|apply ArithmeticTowerSyntax.segment_bounded|
 apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|apply bounded_imp|apply bounded_and|constructor].
Qed.
Definition observe G e c j a (L:forall z,z<21->derives G (Le (a z) (e 2)))
 (P:derives G (covered e c j)) : derives G (inspect e c j a).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 21 G (e 2) _ a L P) as Y;rewrite inspect_subst,!assign_up in Y.
 erewrite inspect_ext in Y;[exact Y|intro i;apply assign_up|intros i K;apply assign_before;exact K].
Defined.
End ArithmeticSourcePacketWindow.
Print Assumptions ArithmeticSourcePacketWindow.template_bounded.
Print Assumptions ArithmeticSourcePacketWindow.observe.
