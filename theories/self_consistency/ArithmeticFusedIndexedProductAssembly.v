(** Construct product validity from its two strict observations in the
    actual parent and child contexts. Domain-shape tables are chosen here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedLookupRecovery ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda ArithmeticFusedResidualObservation
 ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductPath ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedProductValidity.
Module ArithmeticFusedIndexedProductAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module H:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation node:=H.node. Local Abbreviation rn:=rename_term.
Local Abbreviation grd q a i:=(fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;i]).
Local Abbreviation ctx q n D:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [n;D]).
Local Abbreviation fee:=ArithmeticFusedIndexedProductValidity.fee.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition offset_room G q (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)):derives G (Le (Q.src_bound q) (Q.offset_bound q)).
Proof. eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound G q mq)|]. eapply transitive;
 [apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ mq))]. Defined.
Definition node_fit G P n D A s (q:=W.core P) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (sc:derives G (ctx q n D)) (ba:derives G (Le A (Q.src_bound q))) (bs:derives G (Le (sort s) (Q.src_bound q))):
 derives G (Le (node Zero n D A (sort s)) (H.limit P)).
Proof.
 assert (bc:derives G (Le (Q.scope_bound q) (H.box P))) by
 (unfold H.box;eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound G q mq)|eapply transitive with (t:=ArithmeticFusedFutureInsertions.box q);
 [unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick|apply ArithmeticDigitBounds.extend_left]]).
 assert (bsrc:derives G (Le (Q.src_bound q) (H.box P))) by
 (eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound G q mq)|exact bc]).
 eapply H.node_bound;[apply zero| | |eapply transitive;[exact ba|exact bsrc]|eapply transitive;[exact bs|exact bsrc]].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 0 sc)|].
   eapply transitive;[exact bc|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 1 sc)|exact bc].
Defined.
Definition support P w seed g n D A B r b N nt V st:=T.Parameters P w seed g N nt V st r
 (node Zero n D A (sort r)) (node Zero (Succ n) (ext D A) B (sort b)).
Lemma support_ren P w seed g n D A B r b N nt V st f:T.ren f (support P w seed g n D A B r b N nt V st)=
 support (W.ren f P) (rn f w) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f B) (rn f r) (rn f b) (rn f N) (rn f nt) (rn f V) (rn f st).
Proof. unfold support,T.ren,T.action;cbn [T.world T.width0 T.seed T.grade T.nodes T.nt T.supp T.st T.rank T.ann T.child];
 rewrite !ArithmeticFusedScopedPaths.node_ren,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition rates P w size seed g n D A B r b :=ArithmeticFusedIndexedProductEdge.funding (support P w seed g n D A B r b Zero Zero Zero Zero) size.
Definition static P w size seed g n D A B r i b j c l:=let q:=W.core P in And (ArithmeticTypingOffsetSetup.conditions q)
 (And (rates P w size seed g n D A B r b) (And (W.room P) (And (Le (fee (W.price P)) (Q.src_bound q))
 (And (grd q r i) (And (Le (sort r) (Q.src_bound q)) (And (grd q b j) (And (Le (sort b) (Q.src_bound q))
 (And (grd q c l) (fact (Q.src_original q) (Succ (Q.src_bound q)) Maximum [Succ i;j;l]))))))))).
Definition terms P w seed g n D A B r b:=let q:=W.core P in And (ArithmeticFusedPathAnnotation.normal q n A)
 (And (Le A w) (And (Le A (Q.src_bound q)) (And (Le B (Q.src_bound q)) (And (Le (Add n (W.reach P)) w)
 (And (L.state q seed g n D) (And (L.state q seed (Succ g) (Succ n) (ext D A))
 (And (O.validity P seed g (node Zero n D A (sort r))) (O.validity P seed (Succ g) (node Zero (Succ n) (ext D A) B (sort b)))))))))).
Lemma static_ren P w size seed g n D A B r i b j c l f:rename_formula f (static P w size seed g n D A B r i b j c l)=
 static (W.ren f P) (rn f w) (rn f size) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f B) (rn f r) (rn f i) (rn f b) (rn f j) (rn f c) (rn f l).
Proof. unfold static,rates;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedIndexedProductPath.funding_ren,support_ren,
 W.room_ren,ArithmeticFusedIndexedProductValidity.fee_ren,!fact_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma terms_ren P w seed g n D A B r b f:rename_formula f (terms P w seed g n D A B r b)=
 terms (W.ren f P) (rn f w) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f B) (rn f r) (rn f b).
Proof. unfold terms,ArithmeticFusedPathAnnotation.normal;cbn [rename_formula];rewrite fact_rename,!L.state_ren,!O.validity_ren,
 !ArithmeticFusedScopedPaths.node_ren,!ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition assembled G P w size seed g n D A B r i b j c l nt st
 (q:=W.core P) (p:=support P w seed g n D A B r b (ArithmeticFusedIndexedProductStart.node_size q w) nt (ArithmeticFusedIndexedProductStart.sort_size q w) st)
 (fixed:derives G (static P w size seed g n D A B r i b j c l)) (direct:derives G (terms P w seed g n D A B r b))
 (opened:derives G (And (ArithmeticFusedPathAnnotation.models q w (T.nodes p) nt (T.supp p) st) (ArithmeticFusedPathAnnotation.state q w (T.nodes p) nt (T.supp p) st n A))):
 derives G (O.validity P seed g (node Zero n D (pi A B) (sort c))).
Proof.
 eapply (ArithmeticFusedIndexedProductValidity.valid G p n size i b j c l D A B);[|field direct|].
 - unfold ArithmeticFusedIndexedProductValidity.ingredients,ArithmeticFusedIndexedProductPath.inputs,T.resources;
   repeat first [solve [field fixed]|solve [field direct]|solve [field opened]|apply and_intro].
 - eapply (ArithmeticFusedIndexedProductStart.start G p n D A B b c);[reflexivity|reflexivity|field opened|field direct|field direct| | | |].
   + eapply node_fit;[field fixed| |field direct|field fixed].
     assert (hs:derives G (L.state q seed g n D)) by (field direct);field (and_right _ _ _ hs).
   + eapply node_fit;[field fixed| |field direct|field fixed].
     assert (hs:derives G (L.state q seed (Succ g) (Succ n) (ext D A))) by (field direct);field (and_right _ _ _ hs).
   + eapply transitive with (t:=Q.src_bound q);[field direct|apply offset_room;field fixed].
   + eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ direct))))|apply offset_room;field fixed].
Defined.
Definition product G P w size seed g n D A B r i b j c l
 (fixed:derives G (static P w size seed g n D A B r i b j c l)) (direct:derives G (terms P w seed g n D A B r b)):
 derives G (O.validity P seed g (node Zero n D (pi A B) (sort c))).
Proof.
 eapply (ArithmeticFusedIndexedProductStart.with_tables G (W.core P) w n A);[field fixed|field direct| |field direct|].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field direct].
 - intros J f mv nt st models;rewrite O.validity_ren,ArithmeticFusedScopedPaths.node_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose proof (mv _ fixed) as fm;rewrite static_ren in fm. pose proof (mv _ direct) as ca;rewrite terms_ren in ca.
   rewrite ArithmeticFusedIndexedProductStart.node_size_ren,ArithmeticFusedIndexedProductStart.sort_size_ren in models.
   exact (assembled J (W.ren f P) (rn f w) (rn f size) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f A) (rn f B)
     (rn f r) (rn f i) (rn f b) (rn f j) (rn f c) (rn f l) nt st fm ca models).
Defined.
End ArithmeticFusedIndexedProductAssembly.
Print Assumptions ArithmeticFusedIndexedProductAssembly.product.
