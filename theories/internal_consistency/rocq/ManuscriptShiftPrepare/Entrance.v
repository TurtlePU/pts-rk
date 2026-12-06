(** The actual older lookup supplies the complete inputs of the funded weakening replay. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticLookupScope
 ArithmeticLookupFunctionality ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticCallArguments ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptArithmeticElaboration Require SourceGrade.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptStandaloneWeak Require Input Prepare Site Lookup.
From ManuscriptShiftPrepare Require Donor Lifts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Local Abbreviation phase:=Workspace.price.
Local Abbreviation sort:= (unary TSort).
Local Abbreviation ext:=(binary GExtend).

Definition layout (a:env) Y := Input.outputs a Y (a 10).
Definition bill W V := Add(phase(phase W))V.
Definition use G W V H a Y Z := Donor.use G(bill W V)V H(layout a Y)Z.

Lemma adjust G B V H a b Z (same:forall i,a i=b i)(consume:Donor.use G B V H a Z):
 Donor.use G B V H b Z.
Proof.
 intros J f m R AC dd frame raw dim hr fits rows.
 assert(eqv:forall i,Prepare.complete(act f b)AC dd i=Prepare.complete(act f a)AC dd i).
 { intro i;unfold Prepare.complete,act;do 17(destruct i as [|i];[first[reflexivity|rewrite same;reflexivity]|]);rewrite same;reflexivity. }
 apply(consume J f m R AC dd raw dim hr).
 - intros i hi;rewrite <-eqv;exact(fits i hi).
 - exact(Donor.reindex _ _ _ _ _ _ _ eqv rows).
Qed.
Lemma next G J f W V H a Y Z (m:mv G J f)(consume:use G W V H a Y Z):
 use J(rn f W)(rn f V)(rn f H)(act f a)(rn f Y)(rename_formula f Z).
Proof.
 pose proof(Donor.next _ _ _ _ _ _ _ _ m consume)as cont.
 change(Donor.use J(rn f(bill W V))(rn f V)(rn f H)(act f(layout a Y))(rename_formula f Z))in cont.
 unfold bill in cont;cbn [rename_term]in cont;rewrite !Donor.price_ren in cont.
 eapply adjust;[|exact cont]. intro i;unfold layout,Input.outputs,act;do 15(destruct i as [|i];[reflexivity|]);reflexivity.
Qed.
Lemma install G W R V H S a Y g Z (P:=phase W)(classifier:a 10=sort g)(D:Input.source G W R V H a)
 (raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))(dst:derives G(model P S(Succ P)))
 (sc:derives G(row P S Scope[a 2;a 9]))(shift:derives G(row W R Shift[Zero;a 9;Y]))
 (consume:use G W V H a Y Z): derives G Z.
Proof.
 pose proof(Input.chosen D)as typing;unfold Site.orig in typing;rewrite classifier in typing.
 pose(fee:=Lookup.scoped_room G W).
 pose(gr:=CutCodomain.payload _ _ _(snd(CutCodomain.label_fields _ _ _ _ _ _ _ _ typing))).
 pose(nfit:=Workspace.field _ _ _ _ _ 1(Input.number D)).
 eapply ex_elim;[exact(SourceGrade.from_formation _ _ _ _ _ _ _ _ _ _ raw dst fee typing)|].
 unfold shift_formula.
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(num:=and_right _ _ _(here J A))end.
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ dst)as new;rewrite model_rename in new.
 pose proof(m _ md)as height;rewrite Depth.model_ren in height.
 pose proof(m _ shift)as sh;rewrite fact_rename in sh.
 pose proof(m _ sc)as sub;rewrite fact_rename in sub.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 pose(sr:=Lookup.sort_rows _ _ _ _ _ _ new (m _ nfit)(m _ gr)num).
 match goal with |-derives ?J _=>pose(rise:=ArithmeticTermTowerBounds.increasing 256 J (rn Datatypes.S W))end.
 eapply(Lifts.from_shifts _ _ _ _ _ _ _ new height);[|exact(next _ _ _ _ _ _ _ _ _ m consume)].
 apply(Input.with_rows _ _ _ _ _ _ _ _ _ _ E old new rise).
 - exact sub.
 - match goal with |-derives ?J _=>change(derives J (row (phase(rn Datatypes.S W))(rn Datatypes.S S) Scope[rn Datatypes.S(a 2);rn Datatypes.S(a 10)]))end;rewrite classifier;exact(fst sr).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ rise old new sh).
 - match goal with |-derives ?J _=>change(derives J (row (phase(rn Datatypes.S W))(rn Datatypes.S S) Shift[Zero;rn Datatypes.S(a 10);rn Datatypes.S(a 10)]))end;rewrite classifier;exact(snd sr).
Qed.

Theorem at_lookup G W R V H a i X Y g Z (b:=Lookup.at_sort a X g)
 (D:Input.source G W R V H b)(raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (old:derives G(row W R Lookup[a 1;i;X]))(found:derives G(row W R Lookup[ext(a 1)(a 4);Succ i;Y]))
 (consume:use G W V H b Y Z):derives G Z.
Proof.
 pose(shift:=Lookup.tail_shift G W R(a 1)(a 4)i X Y raw old found).
 eapply(OriginalPackets.at_model G(phase W));intros J f S m bound dst.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ md)as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ shift)as raised;rewrite fact_rename in raised.
 pose proof(m _ old)as prev;rewrite fact_rename in prev.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 exact(install _ _ _ _ _ _ _ _ (rn f g)_ eq_refl E src dim dst
   (ArithmeticLookupScope.scope_lookup _ _ _ _ _ _ _ _ _ (Lookup.scoped_room _ _)src dst(Input.context E)prev)raised
   (next _ _ _ _ _ _ _ _ _ m consume)).
Qed.
Print Assumptions at_lookup.
