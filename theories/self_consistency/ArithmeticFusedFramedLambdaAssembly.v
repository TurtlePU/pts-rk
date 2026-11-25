(** Construct product validity from its two strict observations in the
    actual parent and child contexts. Domain-shape tables are chosen here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedLookupRecovery ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda ArithmeticFusedResidualObservation
 ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductPath ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedProductValidity ArithmeticFusedPathClosure ArithmeticFusedIndexedProductAssembly ArithmeticFusedJointPathAbstraction ArithmeticFusedFramedLambdaValidity ArithmeticFusedFramedClassifier ArithmeticFusedFramedLambdaPath ArithmeticFusedJointPathTransport ArithmeticFusedJointPathClassifier.
Module ArithmeticFusedFramedLambdaAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node. Local Abbreviation rn:=rename_term.
Local Abbreviation grd q a i:=(fact (ArithmeticTypingOffsetParameters.src_original q) (Succ (ArithmeticTypingOffsetParameters.src_bound q)) Natural [a;i]).
Local Abbreviation ctx q n D:=(fact (ArithmeticTypingOffsetParameters.scope_table q) (Succ (ArithmeticTypingOffsetParameters.scope_bound q)) Context [n;D]).
Local Abbreviation fee:=ArithmeticFusedIndexedProductValidity.fee.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Local Abbreviation tag:=ArithmeticFusedJointPathAbstraction.Binder.
Local Abbreviation static_rates:=ArithmeticFusedIndexedProductAssembly.rates.
Local Abbreviation lam:=(binary TLam).
Definition static P w size seed g n D A B r i b j:=let q:=ArithmeticFusedFutureGuardedWorld.core P in And (ArithmeticTypingOffsetSetup.conditions q)
 (And (static_rates P w size seed g n D A B r b) (And (Le (fee (ArithmeticFusedFutureGuardedWorld.price P)) (ArithmeticTypingOffsetParameters.src_bound q))
 (And (grd q r i) (And (Le (sort r) (ArithmeticTypingOffsetParameters.src_bound q)) (And (grd q b j) (Le (sort b) (ArithmeticTypingOffsetParameters.src_bound q))))))).
Definition terms P w seed g n D A t B r b:=let q:=ArithmeticFusedFutureGuardedWorld.core P in And (ArithmeticFusedPathAnnotation.normal q n A)
 (And (ArithmeticFusedPathAnnotation.normal q (Succ n) B)
 (And (Le A w) (And (Le B w) (And (Le A (ArithmeticTypingOffsetParameters.src_bound q)) (And (Le B (ArithmeticTypingOffsetParameters.src_bound q)) (And (Le t (ArithmeticTypingOffsetParameters.src_bound q))
 (And (Le (Add (Succ n) (ArithmeticFusedFutureGuardedWorld.reach P)) w) (And (ArithmeticFusedGradedLookup.state q seed g n D) (And (ArithmeticFusedGradedLookup.state q seed (Succ g) (Succ n) (ext D A))
 (And (ArithmeticFusedResidualObservation.validity P seed g (node Zero n D A (sort r))) (And (ArithmeticFusedResidualObservation.validity P seed (Succ g) (node Zero (Succ n) (ext D A) B (sort b)))
 (ArithmeticFusedResidualObservation.validity P seed (Succ g) (node Zero (Succ n) (ext D A) t B))))))))))))).
Lemma static_ren P w size seed g n D A B r i b j f:rename_formula f (static P w size seed g n D A B r i b j)=
 static (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f size) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f B) (rn f r) (rn f i) (rn f b) (rn f j).
Proof. unfold static,static_rates;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedIndexedProductPath.funding_ren,ArithmeticFusedIndexedProductAssembly.support_ren,
 ArithmeticFusedIndexedProductValidity.fee_ren,!fact_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma terms_ren P w seed g n D A t B r b f:rename_formula f (terms P w seed g n D A t B r b)=
 terms (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f t) (rn f B) (rn f r) (rn f b).
Proof. unfold terms,ArithmeticFusedPathAnnotation.normal;cbn [rename_formula];rewrite !fact_rename,!ArithmeticFusedGradedLookup.state_ren,!ArithmeticFusedResidualObservation.validity_ren,
 !ArithmeticFusedScopedPaths.node_ren,!ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition fit G P n D t B (q:=ArithmeticFusedFutureGuardedWorld.core P) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (sc:derives G (ctx q n D))
 (bt:derives G (Le t (ArithmeticTypingOffsetParameters.src_bound q))) (bb:derives G (Le B (ArithmeticTypingOffsetParameters.src_bound q))):derives G (Le (node Zero n D t B) (ArithmeticFusedInsertionPaths.limit P)).
Proof.
 assert (bc:derives G (Le (ArithmeticTypingOffsetParameters.scope_bound q) (ArithmeticFusedInsertionPaths.box P))) by
 (unfold ArithmeticFusedInsertionPaths.box;eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound G q mq)|eapply transitive with (t:=ArithmeticFusedFutureInsertions.box q);
 [unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick|apply ArithmeticDigitBounds.extend_left]]).
 assert (bsrc:derives G (Le (ArithmeticTypingOffsetParameters.src_bound q) (ArithmeticFusedInsertionPaths.box P))) by
 (eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound G q mq)|exact bc]).
 eapply ArithmeticFusedInsertionPaths.node_bound;[apply zero| | |eapply transitive;[exact bt|exact bsrc]|eapply transitive;[exact bb|exact bsrc]].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 0 sc)|].
   eapply transitive;[exact bc|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 1 sc)|exact bc].
Defined.
Definition assembled G P w size seed g n D A t B r i b j nt st (q:=ArithmeticFusedFutureGuardedWorld.core P)
 (N:=ArithmeticFusedIndexedProductStart.node_size q w) (V:=ArithmeticFusedIndexedProductStart.sort_size q w)
 (h:=tag (ArithmeticFusedFutureGuardedWorld.root P) (ArithmeticFusedFutureGuardedWorld.reach P) g n D A t B r i b j N nt V st N nt V st)
 (fixed:derives G (static P w size seed g n D A B r i b j)) (direct:derives G (terms P w seed g n D A t B r b))
 (opened:derives G (And (ArithmeticFusedPathAnnotation.models q w N nt V st) (ArithmeticFusedPathAnnotation.state q w N nt V st n A))):
 derives G (ArithmeticFusedResidualObservation.validity P seed g (node Zero n D (lam A t) (pi A B))).
Proof.
 pose proof (and_left _ _ _ opened) as tables. pose proof (and_left _ _ _ fixed) as mq.
 pose proof (and_left _ _ _ (and_right _ _ _ fixed)) as money.
 assert (depth:derives G (Le (Succ n) w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field direct]).
 pose proof (ArithmeticFusedIndexedProductStart.shape G q w (Succ n) B nt st mq ltac:(field tables) ltac:(field tables) ltac:(field direct) depth ltac:(field direct)) as cod.
 assert (gdom:derives G (ArithmeticFusedGradedLookup.state q seed g n D)) by (field direct).
 assert (gext:derives G (ArithmeticFusedGradedLookup.state q seed (Succ g) (Succ n) (ext D A))) by (field direct).
 pose (v:=ArithmeticFusedFramedLambdaValidity.parent P w seed h).
 pose (vc:=ArithmeticFusedFramedLambdaValidity.codomain P w seed h).
 assert (bf:derives G (Le (ArithmeticFusedJointPathLambda.ann v) (ArithmeticFusedInsertionPaths.limit P))) by (eapply fit;[exact mq|field (and_right _ _ _ gdom)|field direct|field fixed]).
 assert (bs:derives G (Le (ArithmeticFusedJointPathLambda.child v) (ArithmeticFusedInsertionPaths.limit P))) by (eapply fit;[exact mq|field (and_right _ _ _ gext)|field direct|field direct]).
 assert (bz:derives G (Le (ArithmeticFusedJointPathLambda.ann vc) (ArithmeticFusedInsertionPaths.limit P))) by (eapply fit;[exact mq|field (and_right _ _ _ gext)|field direct|field fixed]).
 assert (cv:derives G (ArithmeticFusedJointPathClassifier.value vc (Succ n) Zero (Succ n) (ext D A) B)).
 { apply and_intro;[apply symmetry,arithmetic,addition_zero|apply and_intro;[field (and_right _ _ _ gext)|apply and_intro;[field cod|]]].
   apply ArithmeticFusedPathClosure.identity,bz. }
 assert (dv:derives G (ArithmeticFusedJointPathTransport.motive v n Zero n D (lam A t) (pi A B))).
 { apply and_intro;[apply symmetry,arithmetic,addition_zero|].
   eapply ArithmeticFusedJointPathTransport.pack;[eapply transitive with (t:=ArithmeticTypingOffsetParameters.src_bound q);[field direct|apply ArithmeticFusedIndexedProductAssembly.offset_room,mq]|
     eapply transitive with (t:=ArithmeticTypingOffsetParameters.src_bound q);[field direct|apply ArithmeticFusedIndexedProductAssembly.offset_room,mq]|
     eapply transitive with (t:=ArithmeticTypingOffsetParameters.src_bound q);[field direct|apply ArithmeticFusedIndexedProductAssembly.offset_room,mq]|].
   apply and_intro;[field opened|apply and_intro;[apply ArithmeticFusedPathClosure.identity,bf|apply and_intro;[exact gdom|apply and_intro;[exact gext|apply ArithmeticFusedPathClosure.identity,bs]]]]. }
 apply (ArithmeticFusedFramedLambdaValidity.valid G P w seed size h).
 unfold ArithmeticFusedFramedLambdaValidity.inputs;fold v vc;apply and_intro.
 - unfold ArithmeticFusedFramedLambdaPath.inputs,ArithmeticFusedJointPathLambda.resources;repeat first [exact mq|exact money|exact tables|solve [field fixed]|solve [field direct]|apply and_intro].
 - apply and_intro.
   + unfold ArithmeticFusedFramedClassifier.inputs,ArithmeticFusedJointPathClassifier.resources;
      repeat first [exact mq|exact tables|solve [field money]|solve [field fixed]|apply and_intro].
   + repeat first [exact dv|exact cv|solve [field direct]|solve [field fixed]|apply and_intro].
Defined.
Definition abstraction G P w size seed g n D A t B r i b j
 (fixed:derives G (static P w size seed g n D A B r i b j)) (direct:derives G (terms P w seed g n D A t B r b)):
 derives G (ArithmeticFusedResidualObservation.validity P seed g (node Zero n D (lam A t) (pi A B))).
Proof.
 eapply (ArithmeticFusedIndexedProductStart.with_tables G (ArithmeticFusedFutureGuardedWorld.core P) w n A);[field fixed|field direct| |field direct|].
 - eapply transitive;[apply successor_right,reflexive|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field direct]].
 - intros J f mv nt st models;rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedScopedPaths.node_ren,!ArithmeticBinaryConstructors.binary_rename.
   pose proof (mv _ fixed) as fm;rewrite static_ren in fm. pose proof (mv _ direct) as ca;rewrite terms_ren in ca.
   rewrite ArithmeticFusedIndexedProductStart.node_size_ren,ArithmeticFusedIndexedProductStart.sort_size_ren in models.
   exact (assembled J (ArithmeticFusedFutureGuardedWorld.ren f P) (rn f w) (rn f size) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f t) (rn f B)
     (rn f r) (rn f i) (rn f b) (rn f j) nt st fm ca models).
Defined.
End ArithmeticFusedFramedLambdaAssembly.
Print Assumptions ArithmeticFusedFramedLambdaAssembly.abstraction.
