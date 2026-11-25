(** Fixed leaves, both binders and every noncontracting application in one bottom-up parallel sweep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticParallelPassBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortCodeSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassData ArithmeticPairDeductions ArithmeticReplacementNodeAssembly ArithmeticMultiplicationLaws ArithmeticNormalConstructors ArithmeticScopeConstructors ArithmeticTermNodesBounds.
Module ArithmeticParallelPassNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Import ArithmeticParallelPassData.ArithmeticParallelPassData.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition n_room G w n (N:derives G (Le n w)):derives G (Le n (region w)).
Proof. eapply transitive;[exact N|apply source_region]. Defined.
Definition v_room G w v (V:derives G (Le v (output w))):derives G (Le v (region w)).
Proof. eapply transitive;[exact V|apply output_region]. Defined.
Definition normal_room G w op n t (A:{op=ArithmeticNormalizedProgram.Normal}+{op=ArithmeticNormalizedProgram.AtomicNormal})
 (N:derives G (Le n w)) (T:derives G (Le t w)):derives G (Le (ArithmeticNormalizedProgram.query op [n;t]) (forms w)).
Proof.
 eapply transitive with (t:=ArithmeticNormalizedProgram.query op [region w;region w]).
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply n_room;exact N|apply ArithmeticStructuralCallBounds.pair_monotone;[apply n_room;exact T|apply reflexive]].
 - destruct A as [->| ->];[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition leaf G w p variable n a (M:derives G (ready w p)) (N:derives G (Le n w))
 (B:derives G (Le (unary (ArithmeticNormalConstructors.leaf_tag variable) a) w))
 (S:derives G (scope w p n (unary (ArithmeticNormalConstructors.leaf_tag variable) a))):
 derives G (next w p n (unary (ArithmeticNormalConstructors.leaf_tag variable) a)).
Proof.
 pose (t:=unary (ArithmeticNormalConstructors.leaf_tag variable) a).
 assert (TR:derives G (Le t (region w))) by (apply n_room;exact B).
 eapply (finish G w p n t t M N B);[|exact S| |].
 - eapply (ArithmeticWorkerBodyParallelProgram.fixed _ _ _ _ _ _ _);[get M| |apply run_room;[apply n_room;exact N|exact TR|exact TR]].
   eapply ArithmeticNormalConstructors.atomic;[get M| |apply normal_room;[left;reflexivity|exact N|exact B]].
   eapply (ArithmeticNormalConstructors.leaf _ variable);[get M|exact S|apply normal_room;[right;reflexivity|exact N|exact B]].
 - destruct variable;[eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ true)|eapply (ArithmeticWorkerBodySortSupport.leaf _ _ _ false)];try (get M);try (apply sort_room;exact TR);[apply eq_reflexivity|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[exact B|eapply transitive;[apply ArithmeticOrderDeductions.successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]]].
 - destruct variable;[eapply (ArithmeticBoundedTermNodes.leaf _ _ _ _ true)|eapply (ArithmeticBoundedTermNodes.leaf _ _ _ _ false)];[get M|apply ArithmeticWorkerBodyRankOneWeight.positive| |get M|apply ArithmeticWorkerBodyRankOneWeight.positive|].
   all:apply node_room;[exact TR|apply ArithmeticWorkerBodyRankOneWeight.positive].
Defined.
Definition binary_count G w p q f u F U (M:derives G (ready w p)) (src:derives G (Le (binary (tag q) f u) w))
 (out:derives G (Le (binary (tag q) F U) (region w))) (A:derives G (count w p (weight w f) F)) (B:derives G (count w p (weight w u) U)):
 derives G (count w p (weight w (binary (tag q) f u)) (binary (tag q) F U)).
Proof.
 pose proof (ArithmeticWorkerBodyRankOneWeight.node G (Succ w) (tag q) f u) as J.
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|exact J]|].
 eapply (ArithmeticReplacementNodeAssembly.node _ _ _ q F U (weight w f) (weight w u) (Succ Zero));[get M|apply reflexive| | |].
 - apply node_room;[exact out|eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|eapply transitive;[exact J|apply weight_mass;exact src]]].
 - eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply reflexive]|exact A].
 - eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply reflexive]|exact B].
Defined.
Definition join G w p q n f u F U (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary (tag q) f u) w))
 (L:derives G (all_data w p n f F)) (R:derives G (all_data w p (ArithmeticBinaryConstructors.next q n) u U))
 (run0:derives G (run w p n (binary (tag q) f u) (binary (tag q) F U))):derives G (next w p n (binary (tag q) f u)).
Proof.
 assert (out:derives G (Le (binary (tag q) F U) (region w))) by (apply node_region;[get L|get R]).
 eapply finish;[exact M|exact N|exact B|exact run0| | |].
 - eapply (ArithmeticScopeConstructors.node _ q);[get M|get L|get R|apply scope_room;[apply n_room;exact N|exact out]].
 - eapply (ArithmeticWorkerBodySortSupport.node _ _ _ q);[get M|get L|get R|apply sort_room;exact out].
 - eapply binary_count;[exact M|exact B|exact out|get L|get R].
Defined.
Definition binder G w p lam n f u F U (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary (ArithmeticWorkerBodyParallelProgram.binder_tag lam) f u) w))
 (L:derives G (all_data w p n f F)) (R:derives G (all_data w p (Succ n) u U)):derives G (next w p n (binary (ArithmeticWorkerBodyParallelProgram.binder_tag lam) f u)).
Proof.
 pose (q:=if lam then LamNode else PiNode).
 assert (J:derives G (run w p n (binary (ArithmeticWorkerBodyParallelProgram.binder_tag lam) f u) (binary (ArithmeticWorkerBodyParallelProgram.binder_tag lam) F U))).
 { eapply (ArithmeticWorkerBodyParallelProgram.binder _ lam);[get M|get L|get R|apply run_room;[apply n_room;exact N|apply n_room;exact B|]].
   destruct lam;[apply (node_region _ _ LamNode)|apply (node_region _ _ PiNode)];first [get L|get R]. }
 destruct lam;[eapply (join _ _ _ LamNode)|eapply (join _ _ _ PiNode)];eassumption.
Defined.
Definition neutral G w p shape n f u a b U (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary StructuralCodes.TApp f u) w))
 (L:derives G (all_data w p n f (ArithmeticWorkerBodyParallelProgram.rigid shape a b))) (R:derives G (all_data w p n u U)):derives G (next w p n (binary StructuralCodes.TApp f u)).
Proof.
 eapply (join G w p AppNode);[exact M|exact N|exact B|exact L|exact R|].
 eapply (ArithmeticWorkerBodyParallelProgram.neutral _ shape);[get M|get L|get R|apply run_room;[apply n_room;exact N|apply n_room;exact B|apply (node_region _ _ AppNode);[get L|get R]]].
Defined.
End ArithmeticParallelPassNodes.
Print Assumptions ArithmeticParallelPassNodes.leaf.
Print Assumptions ArithmeticParallelPassNodes.neutral.
