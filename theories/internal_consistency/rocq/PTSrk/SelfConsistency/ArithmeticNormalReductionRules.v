(** Normal sources in the finite contextual reduction rules. Transitivity passes the same normal witness to the second edge after identifying its intermediate term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticWorkerBodyParallelProgram ArithmeticMembershipInterpretation ArithmeticFiniteRelationInduction ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticNormalReductionInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalInversion ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticParallelPassObservation ArithmeticHornProofs ArithmeticContextualBeta.
Module ArithmeticNormalReductionRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram ArithmeticNormalReductionInvariant.ArithmeticNormalReductionInvariant.
Local Abbreviation nf_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation kind:=ArithmeticBinaryConstructors.tag.

Import ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Definition children G q U R m T d n a b (M:derives G (nf_model U R m T d)) (N:derives G (normal T d n (binary (kind q) a b))):derives G (ArithmeticNormalViews.children q T d n a b).
Proof. eapply ArithmeticNormalViews.node_children;[exact M|].
 eapply or_elim;[exact N| |];destruct q;first [eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|apply under;exact M|apply here]|apply here|apply false_elim;eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact M|apply here]].
Defined.
Definition first G q U R m T d n a b (M:derives G (nf_model U R m T d)) (N:derives G (normal T d n (binary (kind q) a b))):derives G (normal T d n a).
Proof. pose proof (and_left _ _ _ (children G q U R m T d n a b M N)) as H;destruct q;[apply or_left|apply or_left|apply or_right];exact H. Defined.
Definition second G q U R m T d n a b (M:derives G (nf_model U R m T d)) (N:derives G (normal T d n (binary (kind q) a b))):derives G (normal T d (next q n) b).
Proof. apply or_left;exact (and_right _ _ _ (children G q U R m T d n a b M N)). Defined.
Definition forbids_beta G U R m T d n f u a b (M:derives G (nf_model U R m T d)) (N:derives G (normal T d n (binary TApp f u))) (E:derives G (Eq f (binary TLam a b))):derives G Bot.
Proof. eapply (ArithmeticNormalInversion.atomic_no_lambda G U R m T d n a b);[exact M|].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (children G AppNode U R m T d n f u M N))];split;[apply eq_reflexivity|split;[exact E|exact tt]].
Defined.
Section WithTable.
Variables (G:list formula) (V Q R m U S h T d x:term).
Hypotheses (C:derives G (candidate V T d Q)) (M:derives G (nf_model U S h T d)).
Definition rule_entry r:=branch r G V R m Q (Succ V) x (inst x (property V T d)).
Local Ltac start k:=
 let A:=fresh "A" in pose proof (push k V G _ C) as A;unfold raise in A;rewrite candidate_rename in A;
 let B:=fresh "B" in pose proof (push k V G _ M) as B;unfold raise in B;rewrite ArithmeticNormalizedFacts.model_rename in B;
 unfold rule_entry,branch,raise;rewrite renamed_instance,property_rename;
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply intro_entry.
Local Ltac prem c j xs:=
 match goal with |-derives ?K _=>let H:=fresh "F" in
 pose proof (recursive_premise K c R m Q (Succ V) x j Context xs ltac:(cbn;lia) eq_refl (here _ _)) as H end.
Local Ltac use_child H:=eapply imp_elim;[eapply child;[match goal with A1:derives _ (candidate _ _ _ _) |- _=>relax A1 end|relax H]|].
Definition identity:rule_entry ArithmeticContextualBeta.identity.
Proof. start 2;apply imp_intro,eq_reflexivity. Defined.
Definition shortcut:rule_entry normal_rule.
Proof. start 2;apply imp_intro,eq_reflexivity. Defined.
Definition chain:rule_entry ArithmeticContextualBeta.chain.
Proof. start 4;prem ArithmeticContextualBeta.chain 0 [Var 0;Var 1;Var 2];prem ArithmeticContextualBeta.chain 1 [Var 0;Var 2;Var 3];apply imp_intro.
 match goal with |-derives ?K _=>assert (E:derives K (Eq (Var 1) (Var 2))) by (use_child F;apply here) end.
 eapply transitivity;[exact E|use_child F0;eapply move;[apply eq_reflexivity|exact E|apply here]].
Defined.
Local Ltac nodes q H J:=apply imp_intro,binary_equal;
 [use_child H;eapply (first _ q);[match goal with B1:derives _ (nf_model _ _ _ _ _) |- _=>relax B1 end|apply here]|use_child J;eapply (second _ q);[match goal with B1:derives _ (nf_model _ _ _ _ _) |- _=>relax B1 end|apply here]].
Definition binder (l:bool):rule_entry (binder_rule (binder_tag l)).
Proof. destruct l.
 - start 5;prem (binder_rule TLam) 0 [Var 0;Var 1;Var 3];prem (binder_rule TLam) 1 [Succ (Var 0);Var 2;Var 4];nodes LamNode F F0.
 - start 5;prem (binder_rule TPi) 0 [Var 0;Var 1;Var 3];prem (binder_rule TPi) 1 [Succ (Var 0);Var 2;Var 4];nodes PiNode F F0.
Defined.
Definition application:rule_entry ArithmeticContextualBeta.apply_rule.
Proof. start 5;prem ArithmeticContextualBeta.apply_rule 0 [Var 0;Var 1;Var 3];prem ArithmeticContextualBeta.apply_rule 1 [Var 0;Var 2;Var 4];nodes AppNode F F0. Defined.
Definition rigid_case k:rule_entry (rigid_rule k).
Proof. destruct k.
 - start 5;prem (rigid_rule SortHead) 0 [Var 0;Var 1;rigid SortHead (Var 4) (Var 5)];prem (rigid_rule SortHead) 1 [Var 0;Var 2;Var 3];nodes AppNode F F0.
 - start 5;prem (rigid_rule VariableHead) 0 [Var 0;Var 1;rigid VariableHead (Var 4) (Var 5)];prem (rigid_rule VariableHead) 1 [Var 0;Var 2;Var 3];nodes AppNode F F0.
 - start 6;prem (rigid_rule ProductHead) 0 [Var 0;Var 1;rigid ProductHead (Var 4) (Var 5)];prem (rigid_rule ProductHead) 1 [Var 0;Var 2;Var 3];nodes AppNode F F0.
 - start 6;prem (rigid_rule ApplicationHead) 0 [Var 0;Var 1;rigid ApplicationHead (Var 4) (Var 5)];prem (rigid_rule ApplicationHead) 1 [Var 0;Var 2;Var 3];nodes AppNode F F0.
 Defined.
Definition beta:rule_entry beta_rule.
Proof. start 7;prem beta_rule 0 [Var 0;Var 1;binary TLam (Var 3) (Var 4)];apply imp_intro,false_elim.
 eapply forbids_beta;[match goal with B1:derives _ (nf_model _ _ _ _ _) |- _=>relax B1 end|apply here|use_child F;eapply (first _ AppNode);[match goal with B1:derives _ (nf_model _ _ _ _ _) |- _=>relax B1 end|apply here]].
Defined.
End WithTable.
End ArithmeticNormalReductionRules.
Print Assumptions ArithmeticNormalReductionRules.chain.
Print Assumptions ArithmeticNormalReductionRules.beta.
