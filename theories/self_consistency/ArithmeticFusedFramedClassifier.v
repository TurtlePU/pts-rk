(** Follow the classifier of the body through the very same reached body path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticRawNormalRecoverySyntax ArithmeticScopePolynomialRecovery ArithmeticWorkerBodyRankOneResult
 ArithmeticScopeCarrier ArithmeticFusedGradedBinder ArithmeticFusedAnnotationEdge ArithmeticFusedPathClosure ArithmeticStructuralCallBounds ArithmeticCallSyntax
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount
 ArithmeticOffsetShiftCoherenceOperations ArithmeticBinaryConstructors ArithmeticOffsetShiftNodeView ArithmeticFusedBinderOffsets
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedGradedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedResidualObservation ArithmeticFusedJointBinderEdge ArithmeticFusedJointPathLambda
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths ArithmeticFusedEnvironmentWidth ArithmeticFusedGradedFunding
 ArithmeticFusedPathAnnotation ArithmeticFusedFutureGuardedWorld ArithmeticFusedPhysicalPrices ArithmeticTypingOffsetOrigin ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductPath ArithmeticFusedJointPathTransport ArithmeticFusedJointPathClassifier ArithmeticFusedVertexInduction ArithmeticBoundedBlockMapping ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions ArithmeticEquality ArithmeticAdditionOrder ArithmeticAdditionAssociativity.
Module ArithmeticFusedFramedClassifier.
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
Definition inputs p size i:=And (ArithmeticTypingOffsetSetup.conditions (core p)) (And (ArithmeticFusedJointPathClassifier.resources p i)
 (And (Le (invoke Scope [ArithmeticFusedJointPathLambda.width0 p;code (ArithmeticFusedJointPathLambda.width0 p)]) size)
 (And (Le (ArithmeticScopePolynomialRecovery.capacity size) (ArithmeticTypingOffsetParameters.src_bound (core p)))
 (Le (ArithmeticRawNormalRecoverySyntax.limit size) (ArithmeticTypingOffsetParameters.src_bound (core p)))))).
Lemma inputs_ren p size i f:rename_formula f (inputs p size i)=inputs (ArithmeticFusedJointPathLambda.ren f p) (rn f size) (rn f i).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedJointPathClassifier.resources_ren,ArithmeticCallSyntax.invoke_rename,
 ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename;cbn [map];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition step G p base size i a n D t B d I k X u B' (aux:derives G (inputs p size i))
 (room:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p))) (ArithmeticFusedJointPathLambda.width0 p))) (prior:derives G (ArithmeticFusedJointPathClassifier.value p base a n D B))
 (req:derives G (ArithmeticFusedJointPathTransport.query p n D t B d I k X u B')) (charge:derives G (Le (Add a d) (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p)))):
 derives G (ArithmeticFusedJointPathClassifier.value p base (Add a d) (Add n d) X B').
Proof.
 pose proof (and_left _ _ _ aux) as mq. pose proof (and_left _ _ _ (and_right _ _ _ aux)) as res.
 assert (eq:derives G (Eq (Add n d) (Add base (Add a d)))) by
 (eapply ArithmeticEquality.transitivity;[apply addition;[field prior|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative]).
 assert (depth:derives G (Le (Add n d) (ArithmeticFusedJointPathLambda.width0 p))) by
 (eapply left_equality;[apply symmetry;exact eq|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact room]]).
 pose proof (and_left _ _ _ req) as scoped. pose proof (and_left _ _ _ scoped) as ask.
 pose proof (and_right _ _ _ scoped) as lookups. pose proof (and_left _ _ _ ask) as edge.
 apply and_intro;[exact eq|apply and_intro;[field lookups|apply and_intro]].
 - eapply (ArithmeticFusedPathAnnotation.after_world G (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.width0 p) (ArithmeticFusedJointPathLambda.nodes p) (ArithmeticFusedJointPathLambda.nt p) (ArithmeticFusedJointPathLambda.supp p) (ArithmeticFusedJointPathLambda.st p) n D d I k X B B' size);
   [exact mq|exact edge|field res|field prior|field ask|exact depth|field aux|field aux|field aux].
 - eapply ArithmeticFusedPathClosure.compose;[field prior|].
   eapply (ArithmeticFusedGradedPaths.edge G (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (ArithmeticFusedJointPathLambda.grade p) a n D B (sort (ArithmeticFusedJointPathLambda.rank p)) d I k X B' (sort (ArithmeticFusedJointPathLambda.rank p)));[exact charge|].
   apply and_intro;[apply and_intro;[|exact lookups]|exact (and_right _ _ _ req)].
   eapply (ArithmeticFusedAnnotationEdge.request G (ArithmeticFusedJointPathLambda.world p) n D d I k X B B' (ArithmeticFusedJointPathLambda.rank p) i);
   [exact mq|exact edge|field prior|field res|field res|field ask].
Defined.
Definition on_path G p base size i D t B a n X u U (aux:derives G (inputs p size i))
 (room:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (ArithmeticFusedJointPathLambda.world p))) (ArithmeticFusedJointPathLambda.width0 p)))
 (initial:derives G (ArithmeticFusedJointPathClassifier.value p base Zero base D B))
 (path:derives G (ArithmeticFusedGradedPaths.path (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (ArithmeticFusedJointPathLambda.grade p) (node Zero base D t B) (node a n X u U))):
 derives G (ArithmeticFusedJointPathClassifier.value p base a n X U).
Proof.
 rewrite <-(ArithmeticFusedJointPathClassifier.matrix_init p base a n X u U);eapply (ArithmeticFusedVertexInduction.on_path G (ArithmeticFusedJointPathLambda.world p) (ArithmeticFusedJointPathLambda.seed p) (ArithmeticFusedJointPathLambda.grade p) (ArithmeticFusedJointPathClassifier.matrix p base) Zero base D t B).
 - apply ArithmeticFusedJointPathClassifier.value_bounded.
 - rewrite ArithmeticFusedJointPathClassifier.matrix_init;exact initial.
 - exact path.
 - intros H f mv a0 n0 D0 t0 V0 d I k Y y V paid req prev. rewrite ArithmeticFusedJointPathClassifier.matrix_ren in prev|-*.
   pose proof (mv _ aux) as ax;rewrite inputs_ren in ax.
   eapply (step H (ArithmeticFusedJointPathLambda.ren f p) (rn f base) (rn f size) (rn f i));[exact ax|exact (mv _ room)|exact prev|exact req|exact paid].
Defined.
End ArithmeticFusedFramedClassifier.
Print Assumptions ArithmeticFusedFramedClassifier.on_path.
