(** Bounded source-code induction replaces only discarded weak certificate
+    payloads. Both raw endpoints, annotations and original guards are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticQuoteSlack ArithmeticNumeralExponent ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWeakReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningBounds.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningConstructors.
Module ArithmeticWeakPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticWeakPruningBounds.ArithmeticWeakPruningBounds.
Import ArithmeticWeakPruningSyntax.ArithmeticWeakPruningSyntax.
Definition local_fields G A n t u x y z
 (HN:derives G (Eq x n)) (HT:derives G (Eq y t)) (HU:derives G (Eq z u))
 (HB:derives G (fields A n t u)) : derives G (fields A x y z).
Proof.
 apply and_intro;[eapply left_equality;[apply symmetry;exact HN|eapply and_left;exact HB]|].
 apply and_intro;[eapply left_equality;[apply symmetry;exact HT|eapply and_left;eapply and_right;exact HB]|].
 eapply left_equality;[apply symmetry;exact HU|do 2 eapply and_right;exact HB].
Defined.
Definition beta_branch G N R m T Z Q A t n d u
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HB:derives G (fields A n t u)) :
 branch target_beta G N R m T (Succ N) (query WeakTarget [n;t;d;u]) (result Z Q A n t u).
Proof.
 pose proof (push 7 N G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 7 N G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 7 N G _ HB) as PB;unfold raise in PB;rewrite fields_rename in PB.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D target_beta R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument D target_beta R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument D target_beta R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as EU;
 assert (LOCAL:derives D (fields (up 7 A) (Var 0) (binary TApp (binary TLam (Var 1) (Var 2)) (Var 3)) (Var 6))) by
 (eapply local_fields;[exact EN|exact ET|exact EU|relax PB]) end.
 cbn [nth] in EN,ET,EU.
 match goal with |-derives ?D _=>pose proof (external_premise D target_beta R m T (Succ N)
 (query WeakTarget [n;t;d;u]) 0 Scope [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 match goal with |-derives ?D _=>pose proof (external_premise D target_beta R m T (Succ N)
 (query WeakTarget [n;t;d;u]) 1 Scope [Succ (Var 0);Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as X1 end.
 match goal with |-derives ?D _=>pose proof (external_premise D target_beta R m T (Succ N)
 (query WeakTarget [n;t;d;u]) 2 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as X2 end.
 match goal with |-derives ?D _=>pose proof (external_premise D target_beta R m T (Succ N)
 (query WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as X3 end.
 match goal with |-derives ?D _=>pose proof (external_premise D target_beta R m T (Succ N)
 (query WeakTarget [n;t;d;u]) 4 Scope [Var 0;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as X4 end.
 eapply equal_n;[exact EN|eapply equal_t;[exact ET|eapply equal_u;[exact EU|]]].
 eapply ArithmeticWeakPruningConstructors.beta;[relax PQ|relax PC|exact LOCAL|exact X0|exact X1|exact X2|exact X3|exact X4].
Defined.
Definition function_branch G N R m T Z Q A t n d u
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HP:derives G (before (property N T Z Q A) t))
 (HB:derives G (fields A n t u)) :
 branch target_function G N R m T (Succ N) (query WeakTarget [n;t;d;u]) (result Z Q A n t u).
Proof.
 pose proof (push 5 N G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 5 N G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 5 N G _ HB) as PB;unfold raise in PB;rewrite fields_rename in PB.
 pose proof (push 5 N G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D target_function R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument D target_function R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument D target_function R m T (Succ N) (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as EU;
 assert (LOCAL:derives D (fields (up 5 A) (Var 0) (binary TApp (Var 1) (Var 2)) (binary TApp (Var 4) (Var 2)))) by
 (eapply local_fields;[exact EN|exact ET|exact EU|relax PB]) end.
 cbn [nth] in EN,ET,EU.
 match goal with |-derives ?D _=>
 pose proof (recursive_premise D target_function R m T (Succ N) (query WeakTarget [n;t;d;u])
 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F0;
 pose proof (external_premise D target_function R m T (Succ N) (query WeakTarget [n;t;d;u])
 0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 eapply equal_n;[exact EN|eapply equal_t;[exact ET|eapply equal_u;[exact EU|]]].
 eapply ArithmeticWeakPruningConstructors.function;[relax PQ|relax PC|exact LOCAL|exact X0|].
 eapply prior;[relax PP|eapply right_equality;[exact ET|apply first_bound]|exact F0|].
 apply and_intro;[eapply and_left;exact LOCAL|apply and_intro].
 - eapply transitive;[apply forget_successor,first_bound|eapply and_left;eapply and_right;exact LOCAL].
 - eapply transitive;[apply forget_successor,first_bound|do 2 eapply and_right;exact LOCAL].
Defined.
Definition point_step G N R m T Z Q A t n d u
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HP:derives G (before (property N T Z Q A) t))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u)) :
 derives G (result Z Q A n t u).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact MT|exact HF].
 split;[eapply beta_branch;[exact MQ|exact HC|exact HB]|].
 split;[eapply function_branch;[exact MQ|exact HC|exact HP|exact HB]|exact tt].
Defined.
Definition at_step G N R m T Z Q A t
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HP:derives G (before (property N T Z Q A) t)) : derives G (at_code N T Z Q A t).
Proof.
 pose proof (push 3 N G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 3 N G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 3 N G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 3 N G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;
 eapply point_step;[relax PT|relax PQ|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_prune G N R m T Z Q A
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z)) : derives G (All (property N T Z Q A)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PT|relax PQ|relax PC|].
 match goal with |-derives ?D _=>refine (eq_rect _ (fun F=>derives D F) _ _ (past_property N T Z Q A)) end;apply here.
Defined.
Definition construct G N R m T Z Q A n t d u
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z R m Q (Succ Z)))
 (HC:derives G (Le (limit A) Z))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u)) : derives G (result Z Q A n t u).
Proof. pose proof (all_elim G _ t (all_prune G N R m T Z Q A MT MQ HC)) as HA;rewrite property_inst in HA;exact (use_at G N T Z Q A t n d u HA HF HB). Defined.
Definition inputs (f:nat->term):=
 And (ArithmeticNormalizedFacts.model (f 0) (f 1) (f 2) (f 3) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 4) (f 1) (f 2) (f 5) (Succ (f 4)))
 (And (Le (limit (f 6)) (f 4))
 (And (weak (f 0) (f 3) (f 7) (f 8) (f 9) (f 10)) (fields (f 6) (f 7) (f 8) (f 10))))).
Definition output (f:nat->term):=result (f 4) (f 5) (f 6) (f 7) (f 8) (f 10).
Definition from_inputs G f (HI:derives G (inputs f)) : derives G (output f).
Proof. eapply (construct G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|eapply and_left;do 2 eapply and_right;exact HI|
 eapply and_left;do 3 eapply and_right;exact HI|do 4 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (inputs (fun i=>Var (10-i))) (output (fun i=>Var (10-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro,from_inputs,here. Defined.
End ArithmeticWeakPruning.
Print Assumptions ArithmeticWeakPruning.closed.
Print Assumptions ArithmeticWeakPruning.construct.
