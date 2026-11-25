(** The scoped computed head selects either an actual contraction or the unique rigid shape, including when the lambda only appears during the pass. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassBeta ArithmeticHornCases ArithmeticClauseArguments ArithmeticCheckerInversion.
Module ArithmeticParallelPassShapes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Import ArithmeticParallelPassData.ArithmeticParallelPassData.
Import ArithmeticParallelPassNodes.ArithmeticParallelPassNodes.
Import ArithmeticHornCases.ArithmeticHornCases ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticClauseFormula.ArithmeticClauseFormula.
Inductive form:=leaf (variable:bool)|node (q:mode).
Definition term_of c a b:=match c with leaf var=>unary (ArithmeticNormalConstructors.leaf_tag var) a|node q=>binary (tag q) a b end.
Definition inspect G W R n t B (M:derives G (model W R (Succ W))) (S:derives G (fact R (Succ W) Scope [n;t]))
 (F:forall J f c a b,ArithmeticSourceModelWitnesses.extends G J f->derives J (Eq (rename_term f t) (term_of c a b))->derives J (rename_formula f B)):derives G B.
Proof.
 eapply checker;[|exact M|eapply and_left;exact S|eapply and_right;exact S].
 Local Ltac branch_at G W R n t B F c a b cl k:=
 unfold branch,raise;apply (F _ (fun i=>k+i) c a b);[apply ArithmeticSourceModelWitnesses.under_block|
 match goal with |-derives (?E::?J) _=>apply symmetry;exact (argument _ cl R (Succ W) Scope [Var 0;term_of c a b] [n;t] 1 eq_refl (here J E)) end].
 split;[branch_at G W R n t B F (leaf false) (Var 1) Zero scope_sort 3|].
 split;[branch_at G W R n t B F (leaf true) (Var 1) Zero scope_variable 3|].
 split;[branch_at G W R n t B F (node PiNode) (Var 1) (Var 2) (scope_binder StructuralCodes.TPi) 3|].
 split;[branch_at G W R n t B F (node LamNode) (Var 1) (Var 2) (scope_binder StructuralCodes.TLam) 3|].
 split;[branch_at G W R n t B F (node AppNode) (Var 1) (Var 2) scope_application 3|exact tt].
Defined.
Definition equal_output G w p n t a b (E:derives G (Eq a b)) (P:derives G (all_data w p n t a)):derives G (all_data w p n t b).
Proof.
 pose proof (eq_subst G a b (all_data (shift_term w) (acted Datatypes.S p) (shift_term n) (shift_term t) (Var 0))) as F.
 unfold all_data,inst in F;cbn [subst_formula subst_term replace_zero] in F;rewrite !point_subst,!ArithmeticWorkerBodyRankOneResult.code_subst,!instantiate_shift_term in F.
 assert (K:forall j,subst_term (replace_zero a) (acted Datatypes.S p j)=p j) by (intro j;apply instantiate_shift_term).
 assert (L:forall j,subst_term (replace_zero b) (acted Datatypes.S p j)=p j) by (intro j;apply instantiate_shift_term).
 rewrite (point_ext _ _ _ _ _ _ K),(point_ext _ _ _ _ _ _ L) in F;exact (F E P).
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Theorem apply_head G w p n f u F U (M:derives G (ready w p)) (N:derives G (Le n w)) (B:derives G (Le (binary StructuralCodes.TApp f u) w))
 (L:derives G (all_data w p n f F)) (R:derives G (all_data w p n u U)):derives G (next w p n (binary StructuralCodes.TApp f u)).
Proof.
 eapply (inspect G (scopes w) (p 2) n F);[get M|get L|];intros J g c a b m E.
 pose proof (m _ M) as M1;rewrite ready_rename in M1;pose proof (m _ N) as N1;pose proof (m _ B) as B1;cbn [rename_formula] in B1;rewrite binary_rename in B1;
 pose proof (m _ L) as L1;rewrite all_data_rename in L1;pose proof (m _ R) as R1;rewrite all_data_rename in R1.
 pose proof (equal_output _ _ _ _ _ _ _ E L1) as F1.
 rewrite next_rename,binary_rename.
 destruct c as [[|]|[| |]].
 - exact (neutral _ _ _ ArithmeticWorkerBodyParallelProgram.VariableHead _ _ _ a b _ M1 N1 B1 F1 R1).
 - exact (neutral _ _ _ ArithmeticWorkerBodyParallelProgram.SortHead _ _ _ a b _ M1 N1 B1 F1 R1).
 - exact (neutral _ _ _ ArithmeticWorkerBodyParallelProgram.ProductHead _ _ _ a b _ M1 N1 B1 F1 R1).
 - exact (ArithmeticParallelPassBeta.contract _ _ _ _ _ _ a b _ M1 N1 B1 F1 R1).
 - exact (neutral _ _ _ ArithmeticWorkerBodyParallelProgram.ApplicationHead _ _ _ a b _ M1 N1 B1 F1 R1).
Qed.
End ArithmeticParallelPassShapes.
Print Assumptions ArithmeticParallelPassShapes.apply_head.
