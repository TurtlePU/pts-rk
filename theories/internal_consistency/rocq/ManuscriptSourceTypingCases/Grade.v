(** Select and encode the rank of the product classifier of an abstraction. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require GradeDispatch Workspace.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Definition use G z i j Z:=forall J f,mv G J f->forall S v u,
 derives J(raw(it 512(rn f z))S)->
 derives J(row(it 512(rn f z)) S Maximum[Succ(rn f i);rn f j;v])->
 derives J(row(it 512(rn f z)) S Natural[u;v])->derives J(rename_formula f Z).

Lemma at_rank G z S i j v Z (Q:=it 512 z)(M:derives G(raw Q S))
 (fee:le G v(it 2 z))(max:derives G(row Q S Maximum[Succ i;j;v]))
 (accept:use G z i j Z):derives G Z.
Proof.
 assert(room:le G(ArithmeticNumericEnvelopes.head_limit v)Q).
 { change(ArithmeticNumericEnvelopes.head_limit v)with(subst_term(fun _=>v)(ArithmeticNumericEnvelopes.head_limit(Var 0))).
   eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;exact fee|].
   unfold Q;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 eapply ex_elim;[exact(ArithmeticNaturalTotality.natural_total G Q S v M room)|].
 match goal with |-derives (?A::?B) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here B A)end.
 apply(accept _ Datatypes.S m (shift_term S)(shift_term v)(Var 0)).
 - pose proof(m _ M)as mm;rewrite model_rename in mm;unfold Q in mm;rewrite ArithmeticTermTowerBounds.iterate_rename in mm;exact mm.
 - pose proof(m _ max)as mx;rewrite fact_rename in mx;cbn [rename_term]in mx;unfold Q in mx;rewrite ArithmeticTermTowerBounds.iterate_rename in mx;exact mx.
 - unfold shift_term;rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact(and_right _ _ _(and_right _ _ _ h)).
Qed.
Theorem choose G z i j Z (ci:le G i z)(cj:le G j z)(accept:use G z i j Z):derives G Z.
Proof.
 eapply(Supply.open_one Supply.raw G(it 512 z)Zero Zero);intros J f mf S fee M.
 rewrite ArithmeticTermTowerBounds.iterate_rename in M.
 set(t:=rn f z);set(x:=rn f i);set(y:=rn f j).
 pose(big:=ArithmeticTermTowerBounds.increasing 2 J t).
 assert(sx:le J(Succ x)(it 2 t)).
 { change(Succ x)with(subst_term(fun _=>x)(Succ(Var 0)));eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;exact(mf _ ci)|].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(sy:=transitive _ _ _ _(mf _ cj)big).
 assert(space:le J(Workspace.price(it 2 t))(it 512 t)).
 { unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia. }
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare J(Succ x)y)| |].
 - eapply(at_rank _ t S x y y _ (under _ _ _ M)(under _ _ _ sy)).
   + exact(GradeDispatch.upper_max _ _ _ (it 2 t)(Succ x)y true(under _ _ _ M)(under _ _ _ space)(under _ _ _ sx)(under _ _ _ sy)(here _ _)).
   + shelve.
 - eapply(at_rank _ t S x y (Succ x) _ (under _ _ _ M)(under _ _ _ sx)).
   + exact(GradeDispatch.upper_max _ _ _ (it 2 t)(Succ x)y false(under _ _ _ M)(under _ _ _ space)(under _ _ _ sx)(under _ _ _ sy)(ArithmeticCallBounds.forget_successor _ _ _ (here _ _))).
   + shelve.
 Unshelve.
 all: intros I g mg T v u raw mx nu;rewrite ArithmeticDomainSyntax.rename_formula_comp;
   apply(accept I (fun n=>g(f n)) (fun B h=>ltac:(pose proof(mg _ (under _ _ _ (mf _ h)))as moved;
       rewrite ArithmeticDomainSyntax.rename_formula_comp in moved;exact moved)) T v u);
   unfold t,x,y in raw,mx,nu;rewrite !ArithmeticEquality.rename_term_comp in raw,mx,nu;try assumption.
 all:rewrite (ArithmeticEquality.rename_term_comp i g f),(ArithmeticEquality.rename_term_comp j g f) in mx;exact mx.
Qed.
Print Assumptions choose.
