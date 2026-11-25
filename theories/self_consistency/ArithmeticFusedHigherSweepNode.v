(** Specialize both strict subterm comparisons in the observing frames of
    the original two sweeps and reconstruct their root result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement
 ArithmeticParallelPassUniquenessSyntax ArithmeticFusedHigherSweepCongruence ArithmeticFusedHigherSweepSyntax ArithmeticSuperdevelopmentSubstitutionActionSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedHigherSweepNode.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition paired G p q n x y:=forall K f,mv G K f->forall z w,
 derives K (obs (ren f p)(rn f n)(rn f x)z)->derives K (obs (ren f q)(rn f n)(rn f y)w)->derives K (Eq z w).
Lemma composed p f g n x z:obs (ren g(ren f p))(rn g(rn f n))(rn g(rn f x))z=obs (ren (fun i=>g(f i))p)(rn (fun i=>g(f i))n)(rn (fun i=>g(f i))x) z.
Proof. rewrite !ArithmeticEquality.rename_term_comp;apply ArithmeticParallelPassUniquenessSyntax.obs_ext;intro i;apply ArithmeticEquality.rename_term_comp. Qed.
Definition lift G p q n x y K f (m:mv G K f)(r:paired G p q n x y):paired K (ren f p)(ren f q)(rn f n)(rn f x)(rn f y).
Proof. intros J g mm z w l h;rewrite composed in l,h;exact (r J (fun j=>g(f j))(ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mm) z w l h). Defined.
Definition from_row G P m t u n k x y a b (H:derives G (ArithmeticFusedHigherSweepSyntax.row P m t u))
 (I:derives G (ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs P m t u n k x y a b))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticFusedHigherSweepSyntax.normal P)n y)):
 paired G (ArithmeticFusedHigherSweepSyntax.left P)(ArithmeticFusedHigherSweepSyntax.right P)n a b.
Proof.
 intros K f mv0 z w o1 o2;eapply (ArithmeticFusedHigherSweepSyntax.use K (ren f P)(rn f m)(rn f t)(rn f u)(rn f n)(rn f k)(rn f x)(rn f y)(rn f a)(rn f b) z w);[ | | |exact o1|exact o2].
 - pose proof (mv0 _ H) as e;change (derives K (rename_formula f (ArithmeticSuperdevelopmentSubstitutionInduction.test ArithmeticFusedHigherSweepSyntax.claim P m t u))) in e;rewrite (ArithmeticSuperdevelopmentSubstitutionInduction.test_rename ArithmeticFusedHigherSweepSyntax.claim) in e;exact e.
 - pose proof (mv0 _ I) as e;rewrite ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs_rename in e;exact e.
 - pose proof (mv0 _ N) as e;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in e;exact e.
Defined.
Definition right G mode p q n a b c d z w x y (mp:derives G (frame p))(mq:derives G (frame q))
 (l:derives G (details p mode n a b z x y))(r:derives G (view q mode n c d w))
 (r1:paired G p q n a c)(r2:paired G p q (next mode n)b d):derives G (Eq z w).
Proof.
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact r|];intros K f m X Y h.
 pose proof (m _ mp) as m1;rewrite frame_rename in m1;pose proof (m _ mq) as m2;rewrite frame_rename in m2.
 pose proof (m _ l) as l1;rewrite details_rename in l1.
 eapply ArithmeticFusedHigherSweepCongruence.combine;[exact m1|exact m2|exact l1|exact h| |].
 - eapply (r1 K f m);[exact (and_left _ _ _ l1)|exact (and_left _ _ _ h)].
 - eapply (r2 K f m);rewrite next_rename;[exact (and_left _ _ _ (and_right _ _ _ l1))|exact (and_left _ _ _ (and_right _ _ _ h))].
Defined.
Definition node G mode p q n a b c d z w (mp:derives G (frame p))(mq:derives G (frame q))
 (l:derives G (obs p n (binary (tag mode)a b) z))(r:derives G (obs q n (binary (tag mode)c d) w))
 (r1:paired G p q n a c)(r2:paired G p q (next mode n)b d):derives G (Eq z w).
Proof.
 pose (vl:=ArithmeticParallelPassNodeView.node G p mode _ _ _ _ mp l);pose (vr:=ArithmeticParallelPassNodeView.node G q mode _ _ _ _ mq r).
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact vl|];intros K f m x y h.
 pose proof (m _ mp) as m1;rewrite frame_rename in m1;pose proof (m _ mq) as m2;rewrite frame_rename in m2.
 pose proof (m _ vr) as v2;rewrite view_rename in v2.
 eapply right;[exact m1|exact m2|exact h|exact v2|exact (lift _ _ _ _ _ _ K f m r1)|].
 pose proof (lift _ _ _ _ _ _ K f m r2) as a2;rewrite next_rename in a2;exact a2.
Defined.
End ArithmeticFusedHigherSweepNode.
Print Assumptions ArithmeticFusedHigherSweepNode.node.
