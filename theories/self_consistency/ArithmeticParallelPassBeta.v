(** A newly exposed lambda contracts in the original substitution checker. Sort support and the product of the operand counts fit the same input-only bound as a rigid application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticParallelPassBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortCodeSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassData ArithmeticPairDeductions ArithmeticReplacementNodeAssembly ArithmeticMultiplicationLaws ArithmeticNormalConstructors ArithmeticScopeConstructors ArithmeticTermNodesBounds.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassNodes ArithmeticParallelBetaCounts ArithmeticParallelSortSubstitution ArithmeticExistingRawSubstitution ArithmeticScopeViews ArithmeticSubstitutionScope ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodySortViews ArithmeticModelCarrier ArithmeticSubstitutionNodesSyntax.
Module ArithmeticParallelPassBeta.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Import ArithmeticParallelPassData.ArithmeticParallelPassData.
Import ArithmeticParallelPassNodes.ArithmeticParallelPassNodes.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition compact G w p n t (M:derives G (ready w p)) (N:derives G (Le n (input w))) (T:derives G (Le t (output w))) (S:derives G (scope w p n t)):
 derives G (fact (p 0) (Succ (small w)) Scope [n;t]).
Proof. eapply (ArithmeticScopePolynomialRecovery.from_fields G (scopes w) (p 2) (small w) (p 0) (input w));[get M|get M|apply reflexive|exact S|exact N|eapply transitive;[exact T|apply code_input]]. Defined.
Section Contract.
Variables (G:list formula) (w:term) (p:nat->term) (n f u A b U:term).
Hypotheses (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary StructuralCodes.TApp f u) w))
 (L:derives G (all_data w p n f (binary StructuralCodes.TLam A b))) (R:derives G (all_data w p n u U)).
Definition body_scope:derives G (scope w p (Succ n) b).
Proof. eapply and_right;eapply (ArithmeticScopeViews.node_children _ LamNode);[get M|get L]. Defined.
Definition body_compact:derives G (fact (p 0) (Succ (small w)) Scope [Succ n;b]).
Proof. eapply compact;[exact M|apply scope_input;exact N|eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|get L]|exact body_scope]. Defined.
Definition argument_compact:derives G (fact (p 0) (Succ (small w)) Scope [n;U]).
Proof. eapply compact;[exact M|apply ArithmeticCallBounds.forget_successor,scope_input;exact N|get R|get R]. Defined.
Definition raw_call:derives G (ArithmeticExistingRawSubstitution.result (raw w) (p 1) Zero U b).
Proof. eapply (ArithmeticExistingRawSubstitution.construct G (small w) (p 0));[get M|get M|apply ArithmeticDigitBounds.extend_left|exact argument_compact|exact body_compact|apply zero]. Defined.
Definition from_raw v (F:derives G (fact (p 1) (Succ (raw w)) Substitute [Zero;U;b;v])):derives G (next w p n (binary StructuralCodes.TApp f u)).
Proof.
 assert (VR:derives G (Le v (region w))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 3 F)|apply raw_region]).
 pose proof (ArithmeticWorkerBodyRankOneWeight.product G (Succ w) StructuralCodes.TApp f u) as mult.
 eapply (finish _ _ _ _ _ v M N B).
 - eapply ArithmeticWorkerBodyParallelProgram.beta;[get M|get L|get R|exact F|apply run_room;[apply n_room;exact N|apply n_room;exact B|exact VR]].
 - eapply (ArithmeticSubstitutionScope.scope_substitute _ (raw w) (scopes w) (p 1) (p 2) n Zero U b v);[apply ArithmeticScopeCarrier.field_limit;apply raw_region|get M|get M|apply zero| |get R|exact F].
   eapply (ArithmeticModelCarrier.original_fact _ (small w) (raw w) (p 0) (p 1));[apply ArithmeticAdditionCancellation.extend_right|get M|get M|exact body_compact].
 - eapply (ArithmeticParallelSortSubstitution.preserve _ (raw w) (p 1));[get M|get M|apply sort_room,raw_region| |get R|exact F].
   eapply and_right;eapply (ArithmeticWorkerBodySortViews.children _ LamNode);[get M|get L].
 - eapply ArithmeticBoundedTermNodes.enlarge;[exact mult|].
   eapply (ArithmeticParallelBetaCounts.substitute _ (raw w) (p 1) (nodes w) (p 5) U b v (weight w f) (weight w u) (mass w));
   [get M|get M|apply node_room;[apply raw_region|apply reflexive]|exact F|eapply transitive;[exact mult|apply weight_mass;exact B]| |get R].
   eapply ArithmeticWorkerBodyRankOneCounts.body_count;[get M|get L].
Defined.
End Contract.
Theorem contract G w p n f u A b U (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary StructuralCodes.TApp f u) w))
 (L:derives G (all_data w p n f (binary StructuralCodes.TLam A b))) (R:derives G (all_data w p n u U)):derives G (next w p n (binary StructuralCodes.TApp f u)).
Proof.
 eapply ex_elim;[exact (raw_call G w p n f u A b U M N L R)|].
 pose proof (renaming _ _ Datatypes.S M) as M1;rewrite ready_rename in M1;pose proof (renaming _ _ Datatypes.S N) as N1;
 pose proof (renaming _ _ Datatypes.S B) as B1;cbn [rename_formula] in B1;rewrite binary_rename in B1;
 pose proof (renaming _ _ Datatypes.S L) as L1;rewrite all_data_rename,binary_rename in L1;
 pose proof (renaming _ _ Datatypes.S R) as R1;rewrite all_data_rename in R1.
 unfold shift_formula;rewrite next_rename,binary_rename.
 eapply (from_raw _ (shift_term w) (acted Datatypes.S p) (shift_term n) (shift_term f) (shift_term u) (shift_term A) (shift_term b) (shift_term U));
 [apply under;exact M1|apply under;exact N1|apply under;exact B1|apply under;exact L1|apply under;exact R1|].
 unfold shift_term;rewrite <-raw_rename;eapply and_right;apply here.
Qed.
End ArithmeticParallelPassBeta.
Print Assumptions ArithmeticParallelPassBeta.contract.
