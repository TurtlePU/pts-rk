From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace.
Set Universe Polymorphism.
Section Execution.
Context {S A:Set}(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive walk:graph S A->nat->nat->graph S A->Prop:=
 |end_at x y:equivalent x y->walk x 0 0 y
 |advance x y z d v w:round pos rules x w y->walk y d v z->walk x (Datatypes.S d)(w+v)z.
Lemma rewire x y d v(w:walk x d v y):forall l r,equivalent l x->equivalent y r->walk l d v r.
Proof. induction w;intros l r L R;[constructor;eapply across;[exact L|eapply across;eassumption]|];eapply advance;[eapply reroute;[exact L|exact H|constructor]|eapply IHw;[constructor|exact R]]. Qed.
Lemma link x y d v:walk x d v y->forall z n w,walk y n w z->walk x(d+n)(v+w)z.
Proof. induction 1;intros t m a C;cbn [Nat.add];[eapply rewire;[exact C|exact H|constructor]|];rewrite <-Nat.add_assoc;eapply advance;[exact H|apply IHwalk,C]. Qed.
Lemma one x y:round pos rules x 1 y->walk x 1 1 y.
Proof. intro H;eapply advance with(w:=1)(v:=0)(d:=0);[exact H|constructor;constructor]. Qed.
Lemma travel x d v y:RAMPortTrace.path pos rules x d v y->walk x d v y.
Proof. induction 1;[constructor;constructor|eapply advance;eassumption]. Qed.
Theorem realize x d v y:walk x d v y->0<d->RAMPortTrace.path pos rules x d v y.
Proof. induction 1;[lia|intros _;destruct d;[inversion H0;subst;replace(w+0)with w by lia;eapply RAMPortTrace.one;eapply reroute;[constructor|exact H|eassumption]|eapply RAMPortTrace.step;[exact H|apply IHwalk;lia]]]. Qed.
End Execution.
