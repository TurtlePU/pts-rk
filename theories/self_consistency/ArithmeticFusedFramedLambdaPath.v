(** The annotation and the body of an abstraction follow the same table at successive cutoffs. *)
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
 ArithmeticFusedPathAnnotation ArithmeticFusedFutureGuardedWorld ArithmeticFusedPhysicalPrices ArithmeticTypingOffsetOrigin ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductPath ArithmeticFusedJointPathTransport ArithmeticFusedJointPathClassifier ArithmeticFusedVertexInduction ArithmeticBoundedBlockMapping ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions ArithmeticEquality ArithmeticAdditionOrder ArithmeticAdditionAssociativity.
Module ArithmeticFusedFramedLambdaPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation grd q a i:=(fact (ArithmeticTypingOffsetParameters.src_original q) (Succ (ArithmeticTypingOffsetParameters.src_bound q)) Natural [a;i]).
Local Abbreviation ctx q n D:=(fact (ArithmeticTypingOffsetParameters.scope_table q) (Succ (ArithmeticTypingOffsetParameters.scope_bound q)) Context [n;D]).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (ArithmeticFusedJointPathLambda.world p)).
Definition inputs p size i:=And (ArithmeticTypingOffsetSetup.conditions (core p))
 (And (ArithmeticFusedJointPathLambda.resources p i) (ArithmeticFusedIndexedProductEdge.funding p size)).
Lemma inputs_ren p size i f:rename_formula f (inputs p size i)=inputs (ArithmeticFusedJointPathLambda.ren f p) (rn f size) (rn f i).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedJointPathLambda.resources_ren,ArithmeticFusedIndexedProductPath.funding_ren;reflexivity. Qed.
Definition advance_at G p size i a n D A0 t B d I k Y u U A' t' B'
 (P0:=ArithmeticFusedJointPathLambda.world p) (q:=ArithmeticFusedFutureGuardedWorld.core P0) (g:=ArithmeticFusedJointPathLambda.grade p) (seed:=ArithmeticFusedJointPathLambda.seed p) (w:=ArithmeticFusedJointPathLambda.width0 p)
 (ins:derives G (inputs p size i))
 (prev:derives G (ArithmeticFusedJointPathLambda.vertex p a n D A0 t B))
 (req:derives G (ArithmeticFusedJointPathLambda.request p n D A0 t B d I k Y u U))
 (charge:derives G (Le (Add a d) (ArithmeticFusedFutureGuardedWorld.reach P0))) (depth:derives G (Le (Add n d) w))
 (view:derives G (ArithmeticFusedJointPathLambda.E.point q k d A0 t B u U A' t' B')):
 derives G (ArithmeticFusedJointPathLambda.point p (Add a d) (Add n d) Y u U A' t' B').
Proof.
 pose proof (and_left _ _ _ ins) as mq. pose proof (and_left _ _ _ (and_right _ _ _ ins)) as res.
 pose proof (and_right _ _ _ (and_right _ _ _ ins)) as money.
 pose proof (and_left _ _ _ req) as sc. pose proof (and_left _ _ _ sc) as ask.
 pose proof (and_left _ _ _ ask) as edge. pose proof (and_right _ _ _ (and_right _ _ _ prev)) as states.
 pose proof (and_right _ _ _ states) as child. pose proof (and_left _ _ _ child) as cs.
 assert (dst:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n d) Y)) by (apply and_intro;[exact (and_right _ _ _ req)|exact (and_right _ _ _ sc)]).
 pose proof (ArithmeticFusedPathAnnotation.after_world G P0 w (ArithmeticFusedJointPathLambda.nodes p) (ArithmeticFusedJointPathLambda.nt p) (ArithmeticFusedJointPathLambda.supp p) (ArithmeticFusedJointPathLambda.st p) n D d I k Y A0 A' size mq edge
    ltac:(field res) ltac:(field prev) ltac:(field view) depth ltac:(field money) ltac:(field money) ltac:(field money)) as next.
 pose proof (ArithmeticFusedAnnotationEdge.request G P0 n D d I k Y A0 A' (ArithmeticFusedJointPathLambda.rank p) i mq edge
    ltac:(field (and_right _ _ _ (and_left _ _ _ states))) ltac:(field res) ltac:(field res) ltac:(field view)) as aq.
 pose proof (ArithmeticFusedResidualObservation.edge G P0 seed g (ArithmeticFusedJointPathLambda.ann p) a n D A0 (sort (ArithmeticFusedJointPathLambda.rank p)) d I k Y A' (sort (ArithmeticFusedJointPathLambda.rank p))
    ltac:(field res) ltac:(field prev) charge aq) as ht.
 assert (head:derives G (Le (invoke Scope [Add n d;A']) size)).
 { eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ money)))))].
   unfold invoke;cbn [tuple_term];repeat first [exact depth|exact (and_right _ _ _ (and_right _ _ _ next))|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose proof (ArithmeticFusedGradedBinder.lift G P0 seed g g n D d I k Y A0 A' size (ArithmeticFusedJointPathLambda.rank p) i t B t' B'
   mq edge dst ltac:(field money) (reflexive _ _) ltac:(field (and_right _ _ _ cs)) ltac:(field (and_left _ _ _ prev))
   ltac:(field view) head ltac:(field money) ltac:(field money)
   ltac:(eapply transitive;[field next|field money])
   ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact depth|field money]])
   ltac:(eapply transitive;[field (and_left _ _ _ prev)|field money]) ltac:(field res) ht ltac:(field view) ltac:(field view)) as lifted.
 apply and_intro;[field view|apply and_intro;[field view|]].
 apply and_intro;[exact next|apply and_intro].
   + eapply ArithmeticFusedPathClosure.compose;[field prev|].
     eapply (ArithmeticFusedGradedPaths.edge G P0 seed g a n D A0 (sort (ArithmeticFusedJointPathLambda.rank p)) d I k Y A' (sort (ArithmeticFusedJointPathLambda.rank p)));[exact charge|].
     apply and_intro;[apply and_intro;[exact aq|field dst]|field dst].
   + apply and_intro;[exact dst|]. eapply ArithmeticFusedJointPathLambda.depth_transport;[apply ArithmeticSuccessorDeductions.left_successor|].
     apply and_intro;[field lifted|]. eapply ArithmeticFusedPathClosure.compose;[field child|].
     eapply (ArithmeticFusedGradedPaths.edge G P0 seed (Succ g) a (Succ n) (binary GExtend D A0) t B d I (Succ k) (binary GExtend Y A') t' B');[exact charge|].
     apply and_intro;[apply and_intro;[field lifted|field (and_right _ _ _ lifted)]|field (and_right _ _ _ lifted)].
Defined.
Definition advance G p size i a n D b t B d I k X u U (aux:derives G (inputs p size i))
 (prior:derives G (ArithmeticFusedJointPathLambda.vertex p a n D b t B)) (req:derives G (ArithmeticFusedJointPathLambda.request p n D b t B d I k X u U))
 (charge:derives G (Le (Add a d) (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p)))) (depth:derives G (Le (Add n d) (ArithmeticFusedJointPathLambda.width0 p))):
 derives G (ArithmeticFusedJointPathLambda.value p (Add a d) (Add n d) X u U).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ req))) as edge.
 assert (cut:derives G (Le k n)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|field (and_left _ _ _ edge)]).
 pose proof (ArithmeticFusedJointPathLambda.E.extract G (core p) n k d b t B u U ltac:(field aux)
   cut ltac:(field (and_right _ _ _ edge)) ltac:(field (and_left _ _ _ prior))
   ltac:(field (and_left _ _ _ (and_left _ _ _ req))) ltac:(field (and_left _ _ _ (and_left _ _ _ req)))) as offsets.
 pose (cap:=ArithmeticTypingOffsetParameters.offset_bound (core p)). pose (f:=fun j:nat=>3+j).
 unfold ArithmeticFusedJointPathLambda.value;eapply (ArithmeticBoundedBlockMapping.map_block 3 cap);[|exact offsets].
 match goal with |- derives ?J _=>assert (mv:forall F,derives G F->derives J (rename_formula f F)) by (intros F h;apply under;exact (push 3 cap G F h)) end.
 pose proof (mv _ aux) as ax;rewrite inputs_ren in ax.
 pose proof (mv _ prior) as pv;rewrite ArithmeticFusedJointPathLambda.vertex_ren in pv.
 pose proof (mv _ req) as rq;rewrite ArithmeticFusedJointPathLambda.request_ren in rq.
 eapply (advance_at _ (ArithmeticFusedJointPathLambda.ren f p) (rn f size) (rn f i) (rn f a) (rn f n) (rn f D)
   (rn f b) (rn f t) (rn f B) (rn f d) (rn f I) (rn f k) (rn f X) (rn f u) (rn f U)
   (Var 2) (Var 1) (Var 0));[exact ax|exact pv|exact rq|exact (mv _ charge)|exact (mv _ depth)|apply here].
Defined.
Definition step G p base size i a n D t V d I k Y u U (all:derives G (inputs p size i))
 (room:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p))) (ArithmeticFusedJointPathLambda.width0 p))) (prev:derives G (ArithmeticFusedJointPathTransport.motive p base a n D t V))
 (req:derives G (ArithmeticFusedJointPathTransport.query p n D t V d I k Y u U)) (charge:derives G (Le (Add a d) (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p)))):
 derives G (ArithmeticFusedJointPathTransport.motive p base (Add a d) (Add n d) Y u U).
Proof.
 assert (eq:derives G (Eq (Add n d) (Add base (Add a d)))) by
 (eapply ArithmeticEquality.transitivity;[apply addition;[field prev|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative]).
 assert (depth:derives G (Le (Add n d) (ArithmeticFusedJointPathLambda.width0 p))) by
 (eapply left_equality;[apply symmetry;exact eq|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact room]]).
 apply and_intro;[exact eq|]. pose (cap:=ArithmeticTypingOffsetParameters.offset_bound (core p)). pose (f:=fun l=>3+l).
 eapply (eliminate 3 cap);[|exact (and_right _ _ _ prev)]. unfold raise;rewrite ArithmeticFusedJointPathTransport.value_ren.
 match goal with |- derives (?H::?J) _=>assert (mv:forall F,derives G F->derives (H::J) (rename_formula f F)) by (intros F h;apply under;exact (push 3 cap G F h));
 pose proof (here J H) as vertex end.
 pose proof (mv _ all) as ax;rewrite inputs_ren in ax. pose proof (mv _ req) as rq;rewrite ArithmeticFusedJointPathTransport.query_ren in rq.
 eapply (advance _ (ArithmeticFusedJointPathLambda.ren f p) (rn f size) (rn f i) (rn f a) (rn f n) (rn f D)
    (Var 2) (Var 1) (Var 0) (rn f d) (rn f I) (rn f k) (rn f Y) (rn f u) (rn f U));[exact ax|field vertex| |exact (mv _ charge)|exact (mv _ depth)].
 eapply ArithmeticFusedJointPathTransport.heads;[field vertex|field vertex|exact rq].
Defined.
Definition on_path G p base size i a n D t V a' n' Y u U (all:derives G (inputs p size i))
 (room:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p))) (ArithmeticFusedJointPathLambda.width0 p)))
 (start:derives G (ArithmeticFusedJointPathTransport.motive p base a n D t V))
 (path:derives G (ArithmeticFusedGradedPaths.path (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (ArithmeticFusedJointPathLambda.grade p) (node a n D t V) (node a' n' Y u U))):
 derives G (ArithmeticFusedJointPathTransport.motive p base a' n' Y u U).
Proof.
 rewrite <-ArithmeticFusedJointPathTransport.matrix_init;eapply (ArithmeticFusedVertexInduction.on_path G (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (ArithmeticFusedJointPathLambda.grade p) (ArithmeticFusedJointPathTransport.matrix p base) a n D t V).
 - apply ArithmeticFusedJointPathTransport.motive_bounded.
 - rewrite ArithmeticFusedJointPathTransport.matrix_init;exact start.
 - exact path.
 - intros H f mv a0 n0 D0 t0 V0 d I k X y C paid req prev. rewrite ArithmeticFusedJointPathTransport.matrix_ren in prev|-*.
   pose proof (mv _ all) as ax;rewrite inputs_ren in ax.
   eapply (step H (ArithmeticFusedJointPathLambda.ren f p) (rn f base) (rn f size) (rn f i));[exact ax|exact (mv _ room)|exact prev|exact req|exact paid].
Defined.
End ArithmeticFusedFramedLambdaPath.
Print Assumptions ArithmeticFusedFramedLambdaPath.on_path.
