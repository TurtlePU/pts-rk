(** Compare the actual first subject pass with the simultaneous operand
    passes at the same row, using the shorter induction result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCheckerFacts
 ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticProjectedRawInput ArithmeticGuardedSweepRemainder
 ArithmeticGuardedJointTail ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames.
Module ArithmeticGuardedJointHistoryReturn.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition finish G N p i b a t u L c x w z H y K {ordinary}(v:observed G N p ordinary)(old:derives G (level p i))
 (d:derives G (data p (Succ i)b a t u L))(e:derives G (data p i c x w z H))
 (eb:derives G (actual (observer Body p)(Succ(p 0))b c))(ea:derives G (actual (observer Argument p)(p 0)a x))
 (et:derives G (actual (observer Subject p)(p 0)t y))(tail:derives G (hist (p 8)(p 9)(p 0)y u i K)):derives G (Eq u (p 10)).
Proof.
 destruct v as [nm nz mb ma ms mr mt bh ah end0].
 pose (eqz:=use G p i c x w z H old e).
 assert (sz:derives G (ArithmeticHereditaryNormalSyntax.normal N (p 0)z)).
 { eapply ArithmeticFactTransport.transport;[|exact nz];repeat first [split|apply eq_reflexivity|exact (symmetry _ _ _ eqz)|exact tt]. }
 eapply transitivity;[apply symmetry|exact eqz].
 eapply (ArithmeticGuardedJointTail.advance G N (observer Body p)(observer Argument p)(observer Subject p)(observer Subject p)(observer Subject p)
 (p 6)(p 7)(p 6)(p 7)(p 0)b c a x t w y z u i H K nm mb ma ms ms ms mr mr).
 - field d.
 - field e.
 - exact (or_right _ _ _ eb).
 - exact ea.
 - exact (or_right _ _ _ et).
 - exists (p 11),(p 12);split;[exact mt|field d].
 - exists (p 11),(p 12);split;[exact mt|field d].
 - exists (p 11),(p 12);split;[exact mt|field d].
 - exists (p 11),(p 12);split;[exact mt|field e].
 - field e.
 - exact tail.
 - exact sz.
Qed.
Definition open_prefix G p n y u i X (h:derives G (prefix (p 0)(p 5)n y u i))
 (go:forall J f,mv G J f->forall K,derives J (hist (rn f (p 0))(rn f (p 5))(rn f n)(rn f y)(rn f u)(rn f i) K)->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact h|];unfold shift_formula;eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));eapply and_right;apply here. Defined.
Local Ltac move_data m h:=let z:=fresh in pose proof (m _ h) as z;rewrite data_ren in z;exact z.
Local Ltac move_pass m h:=let z:=fresh in pose proof (m _ h) as z;rewrite actual_rename in z;exact z.
Local Ltac move_level m h:=let z:=fresh in pose proof (m _ h) as z;rewrite level_ren in z;exact z.
Definition at_prefix G N p i b a t u L c x w z H y {ordinary}(v:observed G N p ordinary)(old:derives G (level p i))
 (d:derives G (data p (Succ i)b a t u L))(e:derives G (data p i c x w z H))
 (eb:derives G (actual (observer Body p)(Succ(p 0))b c))(ea:derives G (actual (observer Argument p)(p 0)a x))
 (et:derives G (actual (observer Subject p)(p 0)t y))(tail:derives G (prefix (p 8)(p 9)(p 0)y u i)):derives G (Eq u (p 10)).
Proof.
 eapply (open_prefix G (observer Subject p)(p 0)y u i _ tail);intros J f m K h.
 eapply (finish J _ (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L)(rn f c)(rn f x)(rn f w)(rn f z)(rn f H)(rn f y) K (raise_observed _ _ _ _ _ m v));
 [move_level m old|move_data m d|move_data m e|move_pass m eb|move_pass m ea|move_pass m et|exact h].
Qed.
Definition compare G N p i b a t u L c x w z H {ordinary}(v:observed G N p ordinary)(old:derives G (level p i))
 (d:derives G (data p (Succ i)b a t u L))(e:derives G (data p i c x w z H))
 (eb:derives G (actual (observer Body p)(Succ(p 0))b c))(ea:derives G (actual (observer Argument p)(p 0)a x)):derives G (Eq u (p 10)).
Proof.
 eapply (ArithmeticGuardedSweepRemainder.first G (observer Subject p)(p 0)t u (Succ i)i L);[apply eq_reflexivity|field d|].
 intros J f m y et h;eapply (at_prefix J _ (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L)(rn f c)(rn f x)(rn f w)(rn f z)(rn f H)y (raise_observed _ _ _ _ _ m v));
 [move_level m old|move_data m d|move_data m e|move_pass m eb|move_pass m ea|exact et|exact h].
Qed.
End ArithmeticGuardedJointHistoryReturn.
Print Assumptions ArithmeticGuardedJointHistoryReturn.compare.
