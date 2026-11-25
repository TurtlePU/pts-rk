(** Use both earlier source rows on the chosen frozen frame, including
    the new graded lookup and all inherited slots in the child frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticExponentLaws ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticWorkerBodyRankOneResult ArithmeticMultiplicationLaws
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedTerminalProductLift ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticTypingOffsetSetup ArithmeticFusedFutureEntry ArithmeticFusedGradedLookup ArithmeticFusedIndexedReserve ArithmeticFusedIndexedLiftActivate
 ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedFramedNormal
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedSpineBinder ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedFormationRows ArithmeticFusedIndexedProductAssembly ArithmeticFusedFramedLambdaAssembly ArithmeticFusedPathAnnotation ArithmeticLiftedEnvironmentSyntax ArithmeticFusedFramedBinderRows ArithmeticFusedZeroHead.
Module ArithmeticFusedFramedLambdaRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation P:=ArithmeticFusedFramedRows.R.Parameters.

Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero). Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Local Abbreviation lam:=(binary TLam).
Definition row G PF F0 p v z f X u Z e d h y
 (ready:ArithmeticFusedFramedRowsDispatch.ready G PF (F0,p)) (setup:ArithmeticFusedFramedSetup.ready G F0 p)
 (C:ArithmeticFusedZeroStructuralInputs.context G F0 v ArithmeticFusedZeroStructuralInputs.Abstraction f) (bs:forall i,i<13->derives G (Le (z i) (ArithmeticFusedZeroFrameSyntax.box F0)))
 (O0:=ArithmeticFusedZeroFrameSyntax.origin F0) (H:=ArithmeticFusedZeroFrameSyntax.terminal F0) (q:=ArithmeticFusedFramedRows.R.core p) (seed:=ArithmeticFusedFramedRows.R.seed p) (g:=Add (ArithmeticFusedFramedRows.R.initial p) d)
 (n:=v 12) (D:=v 13) (E:=v 14) (N:=ArithmeticFusedFramedRows.B.T.carrier O0) (top:=ArithmeticFusedFramedRows.B.top O0 p) (ww:=ArithmeticFusedFramedSetup.width setup)
 (k:=f 0) (G0:=f 1) (A:=f 2) (B0:=f 3) (a:=f 7) (i:=f 8) (b:=f 9) (j:=f 10) (c:=f 11) (l:=f 12)
 (ch:derives G (ArithmeticFusedZeroFrameLift.at_child F0 z k G0 A n D E X)) (lambda:derives G (replaced H Zero n E (lam A (f 4)) (lam X u))) (run:derives G (replaced H Zero n E (pi A B0) (pi X Z)))
 (dom:derives G (ArithmeticFusedFramedRows.spec F0 p k G0 e d A (sort a))) (cod:derives G (ArithmeticFusedFramedRows.spec F0 p (Succ k) (ext G0 A) e (Succ d) B0 (sort b)))
 (body:derives G (ArithmeticFusedFramedRows.spec F0 p (Succ k) (ext G0 A) e (Succ d) (f 4) B0))
 (depth:derives G (Le (Succ d) N)) (paid:derives G (Le (Add N e) (Add d h))) (span:derives G (Le h (ArithmeticFusedFramedRows.R.Q.amount q)))
 (left:derives G (Eq h (Add one y))) (look:derives G (ArithmeticFusedFramedRows.B.L.state q seed g n D))
 (slots:derives G (ArithmeticFusedFramedRows.B.X.slots O0 H (ArithmeticFusedFramedRows.R.world p h) seed top k G0 n D E)):
 derives G (ArithmeticFusedFramedRows.B.X.result (ArithmeticFusedFramedRows.R.world p e) seed g n D (lam X u) (pi X Z)).
Proof.
 pose proof (ArithmeticFusedFramedBinderRows.observe G PF F0 p v z ArithmeticFusedZeroStructuralInputs.Abstraction f X Z e d h y ready setup C bs
 ch run dom cod depth paid span left look slots) as common.
 pose proof (and_left _ _ _ common) as fixed. pose proof (and_right _ _ _ common) as next.
 pose proof (and_left _ _ _ next) as both. pose (vc:=ArithmeticFusedZeroFrameLift.child z n D X). pose proof (and_left _ _ _ ch) as stc.
 pose proof (ArithmeticFusedIndexedFormationRows.bounds G F0 z k G0 A n D E X bs ch (ArithmeticFusedFramedSetup.data_bound setup)) as bc.
 pose proof (ArithmeticFusedIndexedFormationChildren.abstraction G F0 v f z X u Z C bs ch lambda run) as sub.
 pose proof (ArithmeticFusedIndexedFormationChildren.range G F0 v ArithmeticFusedZeroStructuralInputs.Abstraction f z X Z C bs ch run) as cl.
 pose proof (ArithmeticFusedZeroHead.second G H ArithmeticBinaryConstructors.LamNode k A (f 4)
   (ArithmeticFusedZeroStructuralInputs.fixed C ArithmeticFusedZeroFrameLeaves.terminal_model)
   (ArithmeticFusedZeroStructuralInputs.source C ArithmeticFusedZeroStructuralInputs.ParentNormal)) as sn.
 assert (ge:derives G (Eq (Succ g) (Add (ArithmeticFusedFramedRows.R.initial p) (Succ d)))) by (apply symmetry,arithmetic,addition_successor).
 pose proof (ArithmeticFusedIndexedFormationRows.observe G F0 p vc (Succ k) (ext G0 A) (f 4) B0 u Z e (Succ d) y bc stc body sn depth
 (ArithmeticFusedIndexedReserve.remainder G N d e h y paid left) ltac:(field next)
 (ArithmeticFusedFramedBinderRows.grade_state _ q seed (Succ g) (Add (ArithmeticFusedFramedRows.R.initial p) (Succ d)) (Succ n) (ext D X) ltac:(field both) ge) ltac:(field next) (and_left _ _ _ sub) (and_left _ _ _ cl) (and_left _ _ _ (and_right _ _ _ sub))) as actual.
 pose proof (ArithmeticFusedIndexedFormationRows.image_normal G F0 vc (Succ k) (ext G0 A) (f 4) u (ArithmeticFusedZeroStructuralInputs.fixed C) stc (and_left _ _ _ sub)) as nu.
 assert (bu:derives G (Le u (ArithmeticFusedFramedRows.R.Q.src_bound q))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
 exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ n;u] 1 nu)|exact (and_right _ _ _ (ArithmeticFusedFramedSetup.normal_room setup))]).
 eapply (ArithmeticFusedFramedLambdaAssembly.abstraction G (ArithmeticFusedFramedRows.R.world p e) ww (ArithmeticFusedFramedSetup.size setup) seed g n D X u Z a i b j).
 - exact fixed.
 - unfold ArithmeticFusedFramedLambdaAssembly.terms;repeat first [exact bu|solve [field both]|solve [field next]|
   exact (ArithmeticFusedFramedBinderRows.grade_result G (ArithmeticFusedFramedRows.R.world p e) seed _ _ _ _ _ _ actual (symmetry _ _ _ ge))|apply and_intro].
Defined.
End ArithmeticFusedFramedLambdaRows.
Print Assumptions ArithmeticFusedFramedLambdaRows.row.
