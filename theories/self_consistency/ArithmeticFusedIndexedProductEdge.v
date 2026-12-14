(** A paid insertion on a product projects to its domain path and to the
    open codomain path one grade higher, through the same insertion table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticRawNormalRecoverySyntax ArithmeticScopePolynomialRecovery ArithmeticWorkerBodyRankOneResult
 ArithmeticScopeCarrier ArithmeticFusedGradedBinder ArithmeticFusedAnnotationEdge ArithmeticFusedPathClosure ArithmeticStructuralCallBounds
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount
 ArithmeticOffsetShiftCoherenceOperations ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticFusedBinderOffsets
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedGradedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedResidualObservation ArithmeticFusedJointBinderEdge ArithmeticFusedJointPathLambda
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths ArithmeticFusedEnvironmentWidth ArithmeticFusedGradedFunding
 ArithmeticFusedPathAnnotation ArithmeticFusedFutureGuardedWorld ArithmeticFusedPhysicalPrices ArithmeticTypingOffsetOrigin.
Module ArithmeticFusedIndexedProductEdge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module V:=ArithmeticOffsetShiftNodeView.ArithmeticOffsetShiftNodeView.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation grd q a i:=(fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;i]).
Local Abbreviation ctx q n D:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [n;D]).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition lifted_sort G q d I n D k Y b A j (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (loc:derives G (ArithmeticFusedFutureInsertions.world q d I n D k Y))
 (sc:derives G (ctx q (Succ n) (binary GExtend D A))) (gr:derives G (grd q b j)) (fit:derives G (Le (sort b) (Q.src_bound q))):
 derives G (off q (Succ k) d (sort b) (sort b)).
Proof.
 pose (q':=ArithmeticTypingOffsetReamount.at_amount q d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ mq loc) as m.
 eapply (ArithmeticTypingOffsetOperations.classifier_offset G q' (Succ k) b j);[exact m| | |exact gr].
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticTypingOffsetTransport.cutoff _ q' n D k Y m ltac:(field loc))|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 0 sc)|
   exact (ArithmeticTypingOffsetModels.scope_input_bound _ q mq)].
 - exact (transitive _ _ _ _ fit (ArithmeticTypingOffsetModels.source_input_bound _ q mq)).
Defined.
Definition point p a n D b c u U A B:=And (Eq u (pi A B)) (And (Eq U (sort c))
  (T.vertex p a n D A B (sort b))).
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Definition funding p size:=let w:=T.width0 p in let P0:=T.world p in let q:=W.core P0 in
 And (L.room q (T.seed p) (T.grade p)) (And (Le w (W.price P0)) (And (Le (code w) (W.price P0))
 (And (Le (code w) (T.seed p)) (And (Le (invoke Scope [w;code w]) size)
 (And (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound q))
    (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound q))))))).
Definition advance_at G p size i b j c a n D A0 B d I k Y u U A' B'
 (P0:=T.world p) (q:=W.core P0) (g:=T.grade p) (seed:=T.seed p) (w:=T.width0 p)
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (res:derives G (T.resources p i))
 (money:derives G (funding p size)) (gr:derives G (grd q b j)) (fit:derives G (Le (sort b) (Q.src_bound q)))
 (prev:derives G (T.vertex p a n D A0 B (sort b)))
 (req:derives G (P.possible P0 seed g n D (pi A0 B) (sort c) d I k Y u U))
 (charge:derives G (Le (Add a d) (W.reach P0))) (depth:derives G (Le (Add n d) w))
 (view:derives G (V.point ArithmeticBinaryConstructors.PiNode (Q.offset_table q) (Succ (Q.offset_bound q)) k d A0 B u A' B')):
 derives G (point p (Add a d) (Add n d) Y b c u U A' B').
Proof.
 pose proof (and_left _ _ _ req) as sc. pose proof (and_left _ _ _ sc) as ask.
 pose proof (and_left _ _ _ ask) as edge. pose proof (and_right _ _ _ (and_right _ _ _ prev)) as states.
 pose proof (and_right _ _ _ states) as child. pose proof (and_left _ _ _ child) as cs.
 pose proof (lifted_sort G q d I n D k Y b A0 j mq (and_right _ _ _ edge) ltac:(field (and_right _ _ _ cs)) gr fit) as ss.
 assert (dst:derives G (L.state q seed g (Add n d) Y)) by (apply and_intro;[exact (and_right _ _ _ req)|exact (and_right _ _ _ sc)]).
 pose proof (A.after_world G P0 w (T.nodes p) (T.nt p) (T.supp p) (T.st p) n D d I k Y A0 A' size mq edge
    ltac:(field res) ltac:(field prev) ltac:(field view) depth ltac:(field money) ltac:(field money) ltac:(field money)) as next.
 pose proof (ArithmeticFusedAnnotationEdge.request G P0 n D d I k Y A0 A' (T.rank p) i mq edge
    ltac:(field (and_right _ _ _ (and_left _ _ _ states))) ltac:(field res) ltac:(field res) ltac:(field view)) as aq.
 pose proof (O.edge G P0 seed g (T.ann p) a n D A0 (sort (T.rank p)) d I k Y A' (sort (T.rank p))
    ltac:(field res) ltac:(field prev) charge aq) as ht.
 assert (head:derives G (Le (invoke Scope [Add n d;A']) size)).
 { eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ money)))))].
   unfold invoke;cbn [tuple_term];repeat first [exact depth|exact (and_right _ _ _ (and_right _ _ _ next))|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose proof (ArithmeticFusedGradedBinder.lift G P0 seed g g n D d I k Y A0 A' size (T.rank p) i B (sort b) B' (sort b)
   mq edge dst ltac:(field money) (reflexive _ _) ltac:(field (and_right _ _ _ cs)) ltac:(field (and_left _ _ _ prev))
   ltac:(field view) head ltac:(field money) ltac:(field money)
   ltac:(eapply transitive;[field next|field money])
   ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact depth|field money]])
   ltac:(eapply transitive;[field (and_left _ _ _ prev)|field money]) ltac:(field res) ht ltac:(field view) ss) as lifted.
 apply and_intro;[field view|apply and_intro].
 - exact (ArithmeticOffsetShiftCoherenceOperations.sort_value G _ _ _ _ k d c U
    (ArithmeticTypingOffsetOperations.offset_model _ q mq) (and_right _ _ _ (and_right _ _ _ ask))).
 - apply and_intro;[exact next|apply and_intro].
   + eapply ArithmeticFusedPathClosure.compose;[field prev|].
     eapply (P.edge G P0 seed g a n D A0 (sort (T.rank p)) d I k Y A' (sort (T.rank p)));[exact charge|].
     apply and_intro;[apply and_intro;[exact aq|field dst]|field dst].
   + apply and_intro;[exact dst|]. eapply T.depth_transport;[apply ArithmeticSuccessorDeductions.left_successor|].
     apply and_intro;[field lifted|]. eapply ArithmeticFusedPathClosure.compose;[field child|].
     eapply (P.edge G P0 seed (Succ g) a (Succ n) (binary GExtend D A0) B (sort b) d I (Succ k) (binary GExtend Y A') B' (sort b));[exact charge|].
     apply and_intro;[apply and_intro;[field lifted|field (and_right _ _ _ lifted)]|field (and_right _ _ _ lifted)].
Defined.
End ArithmeticFusedIndexedProductEdge.
Print Assumptions ArithmeticFusedIndexedProductEdge.advance_at.
