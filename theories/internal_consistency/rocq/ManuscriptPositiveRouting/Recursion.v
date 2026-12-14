(** Only the physical six-rule certificate indexes induction. Context,
    classifier, subject, marked tree and pass outputs are bounded locals.
    The fixed funding formula is an induction parameter. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import HitTyping Settings.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptPositiveDescent Require Nodes TypedCap.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition range e z:=And(Le(Succ(e 4))z)(Le z(e 2)).
Definition cap e s h z k:=DegreeCaps.cap(e 0)(e 1)s h z k.
Definition task e q n D E s h T g z x y c:=Imp(incoming e n D E q s h T g)
 (Imp(pass e s h x y c)(Imp(cap e s h z(Succ(e 4)))(Imp(range e z)(cap e x y z(e 4))))).
Definition schema (_:bool):=task(fun i=>Var(12+i))(Var 11)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 10).
Lemma matrix b e q v:instance 11 schema b e q v=task e q(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9)(v 10).
Proof. unfold instance,schema,task,incoming,pass,cap,range,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,DegreeProgram.pass,DegreeCaps.cap;
 cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task,incoming,pass,cap,range,CertificateLabels.paired;repeat first[apply bounded_imp|apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma bounds G e q n D E s h T g z x y c(M:derives G(models e))(P:derives G(incoming e n D E q s h T g))
 (S:derives G(pass e s h x y c))(C:derives G(cap e s h z(Succ(e 4)))):
 forall i,i<11->derives G(Le(nth i[n;D;E;s;h;T;g;z;x;y;c]Zero)(e 0)).
Proof.
 pose(t:=and_left _ _ _ P);pose(l:=and_right _ _ _ P).
 intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] ok;try lia.
 1-4,6,7:eapply transitive;[|exact(Settings.six_space _ _ M)];
 first[exact(Workspace.field _ _ _ _ _ 0 t)|exact(Workspace.field _ _ _ _ _ 1 t)|exact(Workspace.field _ _ _ _ _ 2 t)|
 exact(Workspace.field _ _ _ _ _ 4 t)|exact(Workspace.field _ _ _ _ _ 5 t)|exact(Workspace.field _ _ _ _ _ 6 t)].
 - exact(Workspace.field _ _ _ _ _ 1 C).
 - exact(Workspace.field _ _ _ _ _ 2 C).
 - exact(transitive _ _ _ _ (Settings.field _ _ _ _ 3 M S)(Settings.receiver_space _ _ M)).
 - exact(transitive _ _ _ _ (Settings.field _ _ _ _ 4 M S)(Settings.receiver_space _ _ M)).
 - exact(transitive _ _ _ _ (Settings.field _ _ _ _ 5 M S)(Settings.receiver_space _ _ M)).
Qed.
Lemma child G e root q n D E s h T g z x y c(M:derives G(models e))(I:derives G(past(both 11 schema)e root))
 (lt:derives G(Le(Succ q)root))(P:derives G(incoming e n D E q s h T g))
 (S:derives G(pass e s h x y c))(C:derives G(cap e s h z(Succ(e 4))))(Z:derives G(range e z)):
 derives G(cap e x y z(e 4)).
Proof. pose proof(BoundedWalk.child G 11 schema true e root q(fun i=>nth i[n;D;E;s;h;T;g;z;x;y;c]Zero)
 I lt(bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ M P S C))as H;rewrite matrix in H.
 exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ H P) S) C) Z). Qed.
Lemma next_range G e z (B:derives G(range e z)):derives G(range e(Succ(e 4))).
Proof. apply and_intro;[apply reflexive|exact(transitive _ _ _ _ (and_left _ _ _ B)(and_right _ _ _ B))]. Qed.
Lemma raw_range G e z (B:derives G(range e z)):derives G(range e(e 2)).
Proof. exact(and_intro _ _ _(transitive _ _ _ _(and_left _ _ _ B)(and_right _ _ _ B))(reflexive _ _)). Qed.
Lemma range_ren e z f:rename_formula f(range e z)=range(act f e)(rn f z). Proof. reflexivity. Qed.
Lemma cap_ren e s h z k f:rename_formula f(cap e s h z k)=cap(act f e)(rn f s)(rn f h)(rn f z)(rn f k).
Proof. apply Nodes.cap_ren. Qed.
Lemma pass_ren e s h x y c f:rename_formula f(pass e s h x y c)=pass(act f e)(rn f s)(rn f h)(rn f x)(rn f y)(rn f c).
Proof. apply fact_rename. Qed.
Lemma link_ren e s h u v x y c f:rename_formula f(link e s h u v x y c)=link(act f e)(rn f s)(rn f h)(rn f u)(rn f v)(rn f x)(rn f y)(rn f c).
Proof. apply fact_rename. Qed.
Lemma incoming_ren e n D E q s h T g f:rename_formula f(incoming e n D E q s h T g)=
 incoming(act f e)(rn f n)(rn f D)(rn f E)(rn f q)(rn f s)(rn f h)(rn f T)(rn f g).
Proof. apply TypedCap.paired_ren. Qed.
