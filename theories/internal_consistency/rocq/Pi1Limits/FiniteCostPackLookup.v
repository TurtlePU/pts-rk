(** Evaluate the unmodified functional R row on the arithmetic of an
    arbitrary EA model. Using expressions as representatives makes the
    R operations functional without choosing values of relational terms. *)
From Stdlib Require Import Lists.List Setoid.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From ModelData Require Lookup.
From ModelTruth Require Table.
From Robinson Require Import FiniteFold.
From Hw Require Import EAAckermannModelCarrier EAAckermannModel.
From Pi1Limits Require FirstOrderModel.
From Pi1Limits Require Export FiniteCostPackTower.
Import FirstOrder FunctionalSyntax ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Section Raw.
Context {M:ea_rel_structure}.
Local Abbreviation E:=(@expr M).
Definition arithmetic:FirstOrderModel.structure:=
 FirstOrderModel.Build_structure E nil_value (unary 0%nat) plus times same below.
Local Abbreviation val:=(FirstOrderModel.term_at arithmetic).
Local Abbreviation holds:=(FirstOrderModel.formula_at arithmetic).
Context (classic:h_classical)(hm:er_model M).

Theorem literal {n} (rho:Fin n->E) c b i w:
 holds rho(Lookup.row c b i w) <->
 divides(factor(val rho c)(address(val rho i)(val rho w)))(val rho b).
Proof.
 unfold Lookup.row,Lookup.template.
 cbn [Uniform.Language.fm Uniform.Language.tm Uniform.Certificates.row Uniform.Certificates.factor Uniform.Certificates.index
   Uniform.Language.witness Uniform.Language.up Uniform.Language.set Nat.eqb Lookup.slots FirstOrderModel.formula_at FirstOrderModel.term_at].
 setoid_rewrite FirstOrderModel.term_ren.
 set(d:=factor(val rho c)(address(val rho i)(val rho w))).
 assert(eq:unary 0%nat(unary 0%nat(address(val rho i)(val rho w))*val rho c)==d).
 { unfold d,factor;setoid_rewrite(succ_plus hm (unary 0%nat(address(val rho i)(val rho w))*val rho c));
   setoid_rewrite(succ_plus hm (address(val rho i)(val rho w)));reflexivity. }
 rewrite <-(bounded_div classic hm d (val rho b)(factor_pos classic hm _ _)).
 split;intros [q [fit paid]];exists q;split;[exact fit| |exact fit|].
 - setoid_rewrite eq in paid;setoid_rewrite(times_comm classic hm q d)in paid;exact paid.
 - setoid_rewrite eq;setoid_rewrite(times_comm classic hm q d);exact paid.
Qed.
Lemma numeral_value {n} (rho:Fin n->E) k:val rho(numeral k)=number k.
Proof. induction k;[reflexivity|cbn;now rewrite IHk]. Qed.

Theorem row {n} (rho:Fin n->E) c b w p per data word
 (cv:eval(val rho c)per)(bv:eval(val rho b)data)(wv:eval(val rho w)word):
 holds rho(Lookup.row c b (numeral(Table.id p))w) <->
 forall i,eval(id p)i -> physical_entry per data i word.
Proof.
 rewrite literal,numeral_value.
 assert(as_lit:forall x:E,forall v,eval x v -> x==lit v).
 { intros x v value;apply(proj2(values hm x(lit v)v v value(er_eq_refl M(er_model_algebra M hm)v))),er_eq_refl,er_model_algebra,hm. }
 assert(eq:forall i,eval(id p)i ->
    (divides(factor(val rho c)(address(id p)(val rho w)))(val rho b) <-> physical_entry per data i word)).
 { intros i iv;rewrite(entry_exact classic hm);unfold divides,factor,address.
   split;intros [q hit];exists q.
   - setoid_rewrite <-(as_lit _ _ cv);setoid_rewrite <-(as_lit _ _ bv);
     setoid_rewrite <-(as_lit _ _ iv);setoid_rewrite <-(as_lit _ _ wv);exact hit.
   - setoid_rewrite(as_lit _ _ cv);setoid_rewrite(as_lit _ _ bv);
     setoid_rewrite(as_lit _ _ iv);setoid_rewrite(as_lit _ _ wv);exact hit. }
 split;[intros yes i iv;exact(proj1(eq i iv)yes)|].
 intros read;destruct(total hm (id p))as [i iv];exact(proj2(eq i iv)(read i iv)).
Qed.
Theorem readback source D height (z:eah_carrier M D) slots xs width L per data
 (table:represented source D height z slots xs width L per data)
 {n} (rho:Fin n->E) c b w word (cv:eval(val rho c)per)(bv:eval(val rho b)data)
 (wv:eval(val rho w)word)(fit:er_order M word L):
 exists tau,valuation D width slots word tau /\ forall p,List.In p xs ->
 (holds rho(Lookup.row c b(numeral(Table.id p))w) <->
  er_formula_denote (eah_structure M source D height D D z)tau p).
Proof.
 destruct(table word fit)as [tau [digits reads]];exists tau;split;[exact digits|].
 intros p inside;rewrite(row _ _ _ _ _ _ _ _ cv bv wv);split.
 - intros all;destruct(total hm (id p))as [i iv];exact(proj1(reads p inside i iv)(all i iv)).
 - intros yes i iv;exact(proj2(reads p inside i iv)yes).
Qed.
End Raw.
Print Assumptions literal.
Print Assumptions readback.
