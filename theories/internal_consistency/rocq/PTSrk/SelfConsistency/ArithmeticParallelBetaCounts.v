(** A literal raw substitution multiplies the two independently bounded node counts, without requesting either exact count from its caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetContextData ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermNodesProgram ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticParallelPassBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortCodeSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticSubstitutionNodesSyntax ArithmeticProductComparison ArithmeticSourceModelWitnesses.
Module ArithmeticParallelBetaCounts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Notation literals:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Notation output:=ArithmeticWorkerBodyRankOneResult.code.
Definition open_count G C T t x A (D:derives G (ArithmeticBoundedTermNodes.entry C T x t))
 (F:forall J f m,ArithmeticSourceModelWitnesses.extends G J f->derives J (Le m (rename_term f x))->
 derives J (ArithmeticTermNodesProgram.fact (rename_term f C) (rename_term f T) (rename_term f t) m)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact D|];eapply (F _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Section Count.
Variables (G:list formula) (W R C T a b v x y B:term).
Hypotheses (M:derives G (model W R (Succ W))) (N:derives G (ArithmeticTermNodesProgram.model C T))
 (Q:derives G (ArithmeticSubstitutionNodesSyntax.capacity W C B)) (F:derives G (fact R (Succ W) Substitute [Zero;a;b;v])) (J:derives G (Le (Mul x y) B)).
Definition exact_inputs i j (I:derives G (Le i x)) (K:derives G (Le j y)) (U:derives G (ArithmeticTermNodesProgram.fact C T b i))
 (V:derives G (ArithmeticTermNodesProgram.fact C T a j)):derives G (ArithmeticBoundedTermNodes.entry C T (Mul x y) v).
Proof. pose proof (ArithmeticProductComparison.monotone _ _ _ _ _ I K) as L.
 eapply ArithmeticBoundedTermNodes.enlarge;[exact L|eapply ArithmeticSubstitutionNodes.bounded;[exact M|exact N|exact Q|exact U|exact V|exact F|eapply transitive;[exact L|exact J]]].
Defined.
End Count.
Local Ltac move_base m M N Q F J M1 N1 Q1 F1 J1 :=
 pose proof (m _ M) as M1;rewrite model_rename in M1;pose proof (m _ N) as N1;rewrite ArithmeticTermNodesProgram.model_rename in N1;
 pose proof (m _ Q) as Q1;rewrite ArithmeticSubstitutionNodesSyntax.capacity_rename in Q1;pose proof (m _ F) as F1;rewrite fact_rename in F1;pose proof (m _ J) as J1;cbn [rename_formula rename_term map] in M1,F1,J1.
Definition with_argument G W R C T a b v x y B i (M:derives G (model W R (Succ W))) (N:derives G (ArithmeticTermNodesProgram.model C T))
 (Q:derives G (ArithmeticSubstitutionNodesSyntax.capacity W C B)) (F:derives G (fact R (Succ W) Substitute [Zero;a;b;v])) (J:derives G (Le (Mul x y) B))
 (I:derives G (Le i x)) (U:derives G (ArithmeticTermNodesProgram.fact C T b i)) (V:derives G (ArithmeticBoundedTermNodes.entry C T y a)):
 derives G (ArithmeticBoundedTermNodes.entry C T (Mul x y) v).
Proof.
 apply (open_count G _ _ _ _ _ V);intros K f j m HY HH;move_base m M N Q F J M1 N1 Q1 F1 J1.
 pose proof (m _ I) as I1;pose proof (m _ U) as U1;rewrite ArithmeticTermNodesProgram.fact_rename in U1.
 rewrite ArithmeticBoundedTermNodes.entry_rename;exact (exact_inputs _ _ _ _ _ _ _ _ _ _ _ M1 N1 Q1 F1 J1 _ _ I1 HY U1 HH).
Defined.
Theorem substitute G W R C T a b v x y B (M:derives G (model W R (Succ W))) (N:derives G (ArithmeticTermNodesProgram.model C T))
 (Q:derives G (ArithmeticSubstitutionNodesSyntax.capacity W C B)) (F:derives G (fact R (Succ W) Substitute [Zero;a;b;v])) (J:derives G (Le (Mul x y) B))
 (U:derives G (ArithmeticBoundedTermNodes.entry C T x b)) (V:derives G (ArithmeticBoundedTermNodes.entry C T y a)):
 derives G (ArithmeticBoundedTermNodes.entry C T (Mul x y) v).
Proof.
 apply (open_count G _ _ _ _ _ U);intros K f i m HX HH;move_base m M N Q F J M1 N1 Q1 F1 J1.
 pose proof (m _ V) as V1;rewrite ArithmeticBoundedTermNodes.entry_rename in V1.
 rewrite ArithmeticBoundedTermNodes.entry_rename;exact (with_argument _ _ _ _ _ _ _ _ _ _ _ _ M1 N1 Q1 F1 J1 HX HH V1).
Qed.
End ArithmeticParallelBetaCounts.
Print Assumptions ArithmeticParallelBetaCounts.substitute.
