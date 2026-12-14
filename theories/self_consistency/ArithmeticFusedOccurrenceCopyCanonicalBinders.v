(** The backward lambda query holds on every retained sweep, active
    guarded copy and operand offset. All three proofs recover the old
    query from the new lambda's two actual prices. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows
 ArithmeticOccurrenceCopyDescent ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopyNodes ArithmeticFusedOccurrenceCopyRetain ArithmeticFusedOccurrenceCopyBinderParts ArithmeticFusedOccurrenceCopyActiveBinder
 ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyShiftPrices ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyCanonicalQuery.
Module ArithmeticFusedOccurrenceCopyCanonicalBinders.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation completed:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation scope:=ArithmeticScopeViews.node_children. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation struct:=ArithmeticUniformSweepStructural.frame. Local Abbreviation back:=ArithmeticFusedOccurrenceCopyCanonicalQuery.backward.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem sweep G Q A p q d s u x y l r h j (S:ArithmeticUniformSweepSite.site G A p q d(Binder true)s u)
 (F:struct G p true true s d x y l r h j):ArithmeticFusedOccurrenceCopyRetain.routing G(completed Q)p true true s d x y l r h j.
Proof.
 pose (m:=ArithmeticUniformSweepStructural.observer _ _ _ _ _ _ _ _ _ _ _ _ F).
 pose (old:=ArithmeticUniformSweepStructural.prev _ _ _ _ _ _ _ _ _ _ _ _ F);pose (after:=ArithmeticUniformSweepStructural.right _ _ _ _ _ _ _ _ _ _ _ _ F).
 pose (kids:=ArithmeticUniformSweepSite.checked S).
 eapply (back G Q p(s 1)(s 2)(s 3)(s 11)(s 10)(s 4)(s 5)(s 0)(s 6)(s 8)(s 7)(s 9)(s 1)x y(s 11)(s 10)l r d(s 7)j);
 [get m|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4(and_left _ _ _ old))|exact(fst kids)|exact(snd kids)|eapply and_left;eapply and_left;exact after|apply eq_reflexivity|apply eq_reflexivity].
Qed.
Theorem copy G Q p v0 s r P cb d z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p v0 s d r P)(M:derives G(cm cb))
 (loc:ArithmeticFusedOccurrenceCopyActiveLayer.location G(completed Q)p cb P s r true true z f x j i fl xl cap fg fh xg xh k y l g):
 ArithmeticFusedOccurrenceCopyActiveLayer.route G(completed Q)p true true z f x j i fl xl xg.
Proof.
 destruct loc as [root kids tree left right on sel cp].
 pose (m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (grades:=ArithmeticFusedOccurrenceCopyActiveBinder.prices G p v0 s r P cb d(z 1)k y l g true f x j i fl xl(z 2)(z 3)(z 11)(z 10)(z 4)(z 5)cap xg xh(z 0)(z 7)(z 9)F M on(and_left _ _ _ right)(snd kids)sel cp).
 pose (same:=ArithmeticFusedOccurrenceCopyBinderParts.stamps G cb k l f x fl xl j i true(z 11)(z 10)(z 4)(z 5)M(and_right _ _ _ cp)).
 eapply (back G Q p(Succ(z 1))f x j i fl xl cap fg fh xg xh(z 1)(z 2)(z 3)(z 11)(z 10)(z 4)(z 5)(z 0)(z 7)(z 9));
 [get m|eapply left_equality;[apply symmetry;eapply and_left;exact same|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 root)]|eapply and_left;exact left|eapply and_left;exact right|exact(snd kids)|get grades|get grades].
Qed.
Theorem shifted G Q p a z n f x cap fg fh xg xh k(M:derives G(ArithmeticFusedOccurrenceCopyShiftPrices.tables p a))
 (L:ArithmeticFusedOccurrenceCopyShiftLayer.location G(completed Q)p a true true z n f x cap fg fh xg xh k):
 ArithmeticFusedOccurrenceCopyShiftLayer.route G(completed Q)p true true z n f x xg.
Proof.
 destruct L as [root kids old left right ctxt room lf rt sc].
 pose (both:=scope G ArithmeticBinaryConstructors.LamNode(a 0)(a 1)(z 1)(z 2)(z 3)ltac:(get M) sc).
 eapply (back G Q p n f x(z 11)(z 10)(z 4)(z 5)cap fg fh xg xh(z 1)(z 2)(z 3)(z 11)(z 10)(z 4)(z 5)(z 0)(z 7)(z 9));
 [get M|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 4 root)|exact left|exact right|exact(snd kids)|apply eq_reflexivity|].
 eapply ArithmeticFusedOccurrenceCopyShiftPrices.child;[exact M|exact right|exact(snd kids)|exact rt|eapply and_right;exact both].
Qed.
End ArithmeticFusedOccurrenceCopyCanonicalBinders.
Print Assumptions ArithmeticFusedOccurrenceCopyCanonicalBinders.sweep.
Print Assumptions ArithmeticFusedOccurrenceCopyCanonicalBinders.copy.
Print Assumptions ArithmeticFusedOccurrenceCopyCanonicalBinders.shifted.
