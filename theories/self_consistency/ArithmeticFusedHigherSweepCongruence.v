(** Equality after one greedy sweep is a congruence for annotated
    constructors. The two input pairs and their observers may differ. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement
 ArithmeticParallelPassViewSyntax ArithmeticParallelPassEffect ArithmeticParallelPassFunctionality ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedOuterPassLeaves.
Module ArithmeticFusedHigherSweepCongruence.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition related G n x y:=forall K f,mv G K f->forall p q z w,
 derives K (frame p)->derives K (frame q)->derives K (obs p (rn f n)(rn f x)z)->derives K (obs q (rn f n)(rn f y)w)->derives K (Eq z w).
Definition lift G n x y K f (m:mv G K f)(r:related G n x y):related K (rn f n)(rn f x)(rn f y).
Proof.
 intros J g mm p q z w mp mq a b;rewrite !ArithmeticEquality.rename_term_comp in a,b.
 exact (r J (fun j=>g(f j)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mm) p q z w mp mq a b).
Defined.
Definition transport G n a b x y (l:derives G (Eq x a))(h:derives G (Eq y b))(r:related G n a b):related G n x y.
Proof.
 intros K f m p q z w mp mq s t;eapply r;[exact m|exact mp|exact mq|eapply ArithmeticParallelPassNodeAgreement.input;[exact (m _ l)|exact s]|eapply ArithmeticParallelPassNodeAgreement.input;[exact (m _ h)|exact t]].
Defined.
Definition identical G n x:related G n x x.
Proof. intros K g m p q z w mp mq;apply ArithmeticParallelPassFunctionality.observed;assumption. Defined.
Definition terminal G P s n x y (mp:derives G (ArithmeticHereditaryNormalSetup.conditions P))(ms:derives G (frame s))
 (old:derives G (obs s n x y))(normal:derives G (ArithmeticHereditaryNormalSyntax.normal P n y)):related G n x y.
Proof.
 intros K g m p q z w p0 q0 l r.
 pose proof (m _ mp) as m1;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in m1.
 pose proof (m _ ms) as ms1;rewrite frame_rename in ms1.
 pose proof (m _ normal) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 pose proof (m _ old) as h;rewrite obs_rename in h.
 eapply transitivity;[exact (ArithmeticParallelPassFunctionality.observed K p (ren g s) _ _ _ _ p0 ms1 l h)|].
 exact (ArithmeticFusedOuterPassLeaves.fix_normal K _ q _ _ _ m1 q0 nf r).
Defined.
Definition combine G mode p q n a b c d z w x y X Y (mp:derives G (frame p))(mq:derives G (frame q))
 (l:derives G (details p mode n a b z x y))(r:derives G (details q mode n c d w X Y))
 (ex:derives G (Eq x X))(ey:derives G (Eq y Y)):derives G (Eq z w).
Proof.
 pose (ez:=and_right _ _ _ (and_right _ _ _ l));pose (ew:=and_right _ _ _ (and_right _ _ _ r)).
 destruct mode;[| |eapply ArithmeticParallelPassEffect.agree;[exact mp|exact mq|eapply ArithmeticParallelPassEffect.transport;[exact ex|exact ey|exact ez]|exact ew]].
 all:eapply transitivity;[exact ez|eapply transitivity;[exact (binary_equal G _ _ _ _ _ ex ey)|apply symmetry;exact ew]].
Defined.
Definition right G mode p q n a b c d z w x y (mp:derives G (frame p))(mq:derives G (frame q))
 (l:derives G (details p mode n a b z x y))(r:derives G (view q mode n c d w))
 (r1:related G n a c)(r2:related G (next mode n) b d):derives G (Eq z w).
Proof.
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact r|];intros K f m X Y h.
 pose proof (m _ mp) as m1;rewrite frame_rename in m1;pose proof (m _ mq) as m2;rewrite frame_rename in m2.
 pose proof (m _ l) as l1;rewrite details_rename in l1.
 eapply combine;[exact m1|exact m2|exact l1|exact h| |].
 - eapply (r1 K f m);[exact m1|exact m2|exact (and_left _ _ _ l1)|exact (and_left _ _ _ h)].
 - eapply (r2 K f m);[exact m1|exact m2|rewrite next_rename;exact (and_left _ _ _ (and_right _ _ _ l1))|rewrite next_rename;exact (and_left _ _ _ (and_right _ _ _ h))].
Defined.
Definition node G mode n a b c d (r1:related G n a c)(r2:related G (next mode n) b d):
 related G n (binary (tag mode) a b)(binary (tag mode) c d).
Proof.
 intros J g move p q z w mp mq l r;rewrite !binary_rename in l,r.
 pose (vl:=ArithmeticParallelPassNodeView.node J p mode _ _ _ _ mp l).
 pose (vr:=ArithmeticParallelPassNodeView.node J q mode _ _ _ _ mq r).
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact vl|];intros K f m x y detail.
 pose proof (m _ mp) as m1;rewrite frame_rename in m1;pose proof (m _ mq) as m2;rewrite frame_rename in m2.
 pose proof (m _ vr) as v2;rewrite view_rename in v2.
 eapply right;[exact m1|exact m2|exact detail|exact v2|exact (lift _ _ _ _ _ _ m (lift _ _ _ _ _ _ move r1))|].
 pose proof (lift _ _ _ _ _ _ m (lift _ _ _ _ _ _ move r2)) as sb;rewrite !next_rename in sb;exact sb.
Defined.
End ArithmeticFusedHigherSweepCongruence.
Print Assumptions ArithmeticFusedHigherSweepCongruence.node.
