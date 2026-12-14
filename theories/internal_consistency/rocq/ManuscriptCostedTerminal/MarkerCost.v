(** The positive terminal observation has the same written proof, token mass
    and cost for every source rank and for all four ignored Church fields. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTerminal Require Import SortObservation FreshTest.
From ManuscriptArithmeticTransport Require ObservationReserve.
From ManuscriptCostedTerminal Require Import CostRows.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNumeralDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation z:=(atom NZero).
Local Abbreviation nilc:=(atom GEmpty).
Local Abbreviation single x:=(pair_term x nilc).
Local Abbreviation single_mass p:=(Add p Zero).
Fixpoint ignored_mass n:=match n with 0=>one|S j=>mass_arrow Zero(ignored_mass j) end.
Fixpoint ignored_form n:recipe(fm true(ignored n z)(ignored_mass n)):=match n with
 |0=>CostRows.ground|S j=>CostRows.arrow _ _ _ _ CostRows.nil_domain (ignored_form j) end.
Record measured q p:= weigh {
 code:term;
 cost:term;
 row:recipe(wt true q code p cost)
}.
Arguments weigh {_ _} _ _ _.
Arguments code {_ _} _.
Arguments cost {_ _} _.
Arguments row {_ _} _.
Fixpoint discard n:measured(ignored n z)(ignored_mass n)->measured z one:=match n with
 |0=>fun m=>m
 |S j=>fun m=>discard j(weigh _ _ (CostRows.app _ _ _ _ _ _ _ _ (ignored_form j)(row m) CostRows.nil_args))
 end.
Definition first_mass:=mass_arrow(single_mass one)(ignored_mass 4).
Definition first_form:recipe(fm true first_token first_mass):=
 CostRows.arrow _ _ _ _ (CostRows.cons_domain _ _ _ _ CostRows.ground CostRows.nil_domain)(ignored_form 4).
Definition probe_mass:=mass_arrow(single_mass first_mass)one.
Definition used:measured(ignored 4 z)(ignored_mass 4):=weigh _ _
 (CostRows.app _ _ _ _ _ _ _ _ (ignored_form 4)(CostRows.var0 _ _ first_form)
 (CostRows.cons_args _ _ _ _ _ _ _ _ CostRows.sort0 CostRows.nil_args)).
Definition measured_probe:measured probe probe_mass:=weigh _ _
 (CostRows.lam _ _ _ _ _ _ (CostRows.cons_domain _ _ _ _ first_form CostRows.nil_domain)(row(discard 4 used))).
Definition seed:=code measured_probe.
Definition amount:=cost measured_probe.
Definition fee:=CostRows.reserve(row measured_probe).
Lemma same_witness i:SortObservation.witness(FreshTest.sample i)=seed. Proof. reflexivity. Qed.
Lemma mass_value:term_value (fun _=>0) probe_mass=9. Proof. reflexivity. Qed.
Lemma cost_value:term_value (fun _=>0) amount=32. Proof. reflexivity. Qed.
Theorem marker G W R V H U K i (original:derives G(fact R(Succ W) Natural[nc 0;Zero]))
 (O:derives G(ObservationProgram.model V R (Succ W) H))(C:derives G(CostProgram.model U K))
 (room:derives G(Le(FreshTest.needed i)V))(fund:derives G(Le fee U)):
 derives G(accepted V H U K true selected world (sort_input i) probe seed probe_mass amount).
Proof.
 apply and_intro;[exact(SortObservation.sort_tag _ _ _ _ _ _ _ _ _ _ _ _ O original room)|exact(realize(row measured_probe) C fund)].
Qed.
Print Assumptions marker.
