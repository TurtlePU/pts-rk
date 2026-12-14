(** Exact charge of the literal lambda/application witness at the measured domain and payments. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticTreeCodes.
From ManuscriptObservationCost Require Import CostProgram.
From ObserverExpansion Require Rows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition total p m h j:=cost_app p (Add (mass_arrow m p) h) j.
Definition witness xs db ds:=pair_term xs (pair_term (unary CAbstraction db) ds).
Local Ltac local_fit G V B vals fs room:=
 let i:=fresh in intro i;eapply transitive;[exact (Rows.field_at G B vals i fs)|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]].
Theorem exact_weight G U K B xs db ds q m p h j (M:derives G (CostProgram.model U K)) (room:Rows.room G U B)
 (fit:Rows.fits G B [xs;db;ds;q;m;p;h;j])
 (token:derives G (ask K U (fm true q p))) (domain:derives G (ask K U (fm false xs m)))
 (body:derives G (ask K U (wt true q db p h))) (args:derives G (ask K U (wt false xs ds m j))):
 derives G (ask K U (wt true q (witness xs db ds) p (total p m h j))).
Proof.
 pose (vals:=[xs;db;ds;q;m;p;h;j]).
 pose (v:=fun i=>nth i vals Zero).
 assert (lam:derives G (ask K U (wt true (pair_term xs q) (unary CAbstraction db) (mass_arrow m p) (Add (mass_arrow m p) h)))).
 { pose (ls:=[xs;q;db;m;p;h]). assert (f:Rows.fits G B ls) by (cbn [Rows.fits ls];repeat split;first [exact tt|
   exact (Rows.field_at _ _ _ 0 fit)|exact (Rows.field_at _ _ _ 3 fit)|exact (Rows.field_at _ _ _ 1 fit)|exact (Rows.field_at _ _ _ 4 fit)|
   exact (Rows.field_at _ _ _ 5 fit)|exact (Rows.field_at _ _ _ 6 fit)]).
   eapply (install G U K lambda (fun i=>nth i ls Zero));[exact M|local_fit G U B ls f room|exact (domain,(body,tt))|].
   eapply transitive;[Rows.charge G B vals fit (invoke Tree [pair_term (Var 0)(Var 3);unary CAbstraction (Var 1);mass_arrow (Var 4)(Var 5);Add (mass_arrow (Var 4)(Var 5)) (Var 6)])|exact room]. }
 pose (ap:=[q;xs;unary CAbstraction db;ds;p;m;Add (mass_arrow m p) h;j]).
 eapply (install G U K application (fun i=>nth i ap Zero));[exact M| |exact (token,(lam,(args,tt)))|].
 - intro i;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];cbn [ap nth].
   all:first [apply zero|destruct i;apply zero|eapply transitive;[first [exact (Rows.field_at _ _ _ 0 fit)|exact (Rows.field_at _ _ _ 2 fit)|exact (Rows.field_at _ _ _ 3 fit)|exact (Rows.field_at _ _ _ 4 fit)|exact (Rows.field_at _ _ _ 5 fit)|exact (Rows.field_at _ _ _ 7 fit)]|
   eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]]|eapply transitive;[first [Rows.charge G B vals fit (unary CAbstraction (Var 1))|Rows.charge G B vals fit (Add (mass_arrow (Var 4) (Var 5)) (Var 6))]|exact room]].
 - eapply transitive;[Rows.charge G B vals fit (invoke Tree [Var 3;witness (Var 0)(Var 1)(Var 2);Var 5;total (Var 5)(Var 4)(Var 6)(Var 7)])|exact room].
Qed.
Print Assumptions exact_weight.
