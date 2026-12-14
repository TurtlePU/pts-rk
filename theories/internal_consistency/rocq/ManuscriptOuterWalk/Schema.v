(** The old certificate indexes induction; all other source and pass fields
    are universally quantified in the bounded request. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import HitTyping Settings Recursion.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOuterWalk Require Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition task e old n D E s h T g x y count :=Imp(incoming e n D E old s h T g)
 (Imp(pass e s h x y count)(Answer.result e n D E old s x y T g)).
Definition schema (_:bool):=task(fun i=>Var(11+i))(Var 10)(Var 0)(Var 1)(Var 2)(Var 3)
 (Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9).
Definition past e root:=BoundedWalk.past(both 10 schema)e root.
Lemma past_ren e root f:rename_formula f(past e root)=past(act f e)(rn f root).
Proof. apply BoundedWalk.past_ren. Qed.
Lemma matrix b e q v:instance 10 schema b e q v=task e q(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9).
Proof.
 unfold instance,schema,task,incoming,pass,CertificateLabels.paired,CertificateLabels.row,
   GradeInduction.typed,DegreeProgram.pass;cbn [subst_formula];rewrite !fact_subst,Answer.result_sub.
 reflexivity.
Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task;apply bounded_imp;[apply bounded_and;apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply Answer.small]]. Qed.
Lemma bounds G e q n D E s h T g x y count (M:derives G(models e))
 (P:derives G(incoming e n D E q s h T g))(S:derives G(pass e s h x y count)):
 forall i,i<10->derives G(Le(nth i[n;D;E;s;h;T;g;x;y;count]Zero)(e 0)).
Proof.
 pose(t:=and_left _ _ _ P).
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] ok;try lia.
 1-4,6,7:eapply transitive;[|exact(Settings.six_space _ _ M)];
 first[exact(Workspace.field _ _ _ _ _ 0 t)|exact(Workspace.field _ _ _ _ _ 1 t)|exact(Workspace.field _ _ _ _ _ 2 t)|
 exact(Workspace.field _ _ _ _ _ 4 t)|exact(Workspace.field _ _ _ _ _ 5 t)|exact(Workspace.field _ _ _ _ _ 6 t)].
 all:eapply transitive;[|exact(Settings.receiver_space _ _ M)];
 first[exact(Settings.field _ _ _ _ 2 M S)|exact(Settings.field _ _ _ _ 3 M S)|
       exact(Settings.field _ _ _ _ 4 M S)|exact(Settings.field _ _ _ _ 5 M S)].
Qed.
Theorem child G e root q n D E s h T g x y count (M:derives G(models e))(I:derives G(past e root))
 (lt:derives G(Le(Succ q)root))(P:derives G(incoming e n D E q s h T g))
 (S:derives G(pass e s h x y count)):derives G(Answer.result e n D E q s x y T g).
Proof.
 pose proof(BoundedWalk.child G 10 schema true e root q(fun i=>nth i[n;D;E;s;h;T;g;x;y;count]Zero)
 I lt(bounds _ _ _ _ _ _ _ _ _ _ _ _ _ M P S))as row;rewrite matrix in row.
 exact(imp_elim _ _ _(imp_elim _ _ _ row P)S).
Qed.
Print Assumptions child.
