(** Decode the same three R parameters with an arbitrary answer for falsity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Import Theories HSetoidSemantics.
From Uniform Require Language Certificates.
From ModelData Require Lookup.
From ModelTruth Require Table.
From FiniteReflection Require Reading Inference.
From Pi1Limits Require FirstOrderModel TableExtension TableRecovery RelativeR.
Import FirstOrder FunctionalSyntax ListNotations.
Module R:=FirstOrderModel. Module E:=TableExtension. Module F:=RelativeR. Module H:=Hw.Syntax.
Unset Implicit Arguments.

Section Structure.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable rho:hs_valuation M.
Local Abbreviation r:=(E.model M rho).
Local Abbreviation point:=(E.point M).
Local Abbreviation tag:=(E.tag M).
Local Abbreviation num:=(fun i=>tag(E.digit M i)).
Local Abbreviation top:=(tag(E.last M)).
Local Abbreviation period:=(tag(E.period M)).
Local Abbreviation data:=(E.bit M True).
Local Abbreviation value:=(R.term_at r).
Local Abbreviation holds:=(F.read B r).
Local Abbreviation J:=(F.J B).

Lemma member {n}(v:Fin n->point) xs p (inside:In p xs) (yes:holds v p):holds v(flat_disjunction xs).
Proof.
 induction xs as [|a xs ih];[contradiction|].
 cbn [flat_disjunction fold_right]; intro denied;destruct inside as [<-|inside];
 [apply F.explode,denied,yes|apply ih,inside].
Qed.
Lemma schemes n p (pr:@axiom n p)v:holds v p.
Proof.
 destruct pr.
 - cbn [F.read R.term_at];rewrite !E.numeral_at;apply F.unit,E.equal_same;reflexivity.
 - cbn [F.read R.term_at];rewrite !E.numeral_at;apply F.unit,E.equal_same;reflexivity.
 - cbn [F.read neg];rewrite !E.numeral_at;intros hit;apply hit;intros [eq _];exfalso;apply H;injection eq;auto.
 - intros x covered;apply F.stable;intro deny;apply covered;intro bound;apply deny.
   change(E.order M x(value(R.extend r v x)(numeral k))) in bound;rewrite E.numeral_at in bound.
   assert(parts:exists i,i<=k /\ E.same M x(num i)).
   { destruct x as [t val];destruct t;cbn [E.order fst E.tag] in bound;try contradiction.
     eexists;split;[exact bound|split;[reflexivity|discriminate]]. }
   destruct parts as [i [range eq]];eapply member with(p:=equal(variable fzero)(numeral i)).
   + apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia].
   + cbn [F.read R.term_at];rewrite E.numeral_at;apply F.unit,eq.
 - intro x. assert(cmp:E.order M x(num k) \/ E.order M(num k)x).
   { destruct x as [t val];destruct t;cbn [E.order E.tag fst];auto using Nat.le_ge_cases. }
   destruct cmp as [l|rr].
   + eapply member;[left;reflexivity|];cbn [F.read R.term_at];rewrite E.numeral_at;apply F.unit,l.
   + eapply member;[right;left;reflexivity|];cbn [F.read R.term_at];rewrite E.numeral_at;apply F.unit,rr.
Qed.
Fixpoint interpret v p:Prop:=match p with
 | H.All q=>forall x,interpret(hs_extend M x v)q
 | H.Not q=>interpret v q -> B | H.Imp a b=>interpret v a -> interpret v b
 | a=>J(hs_formula_denote M v a) end.
Lemma interpret_ext p:forall v u,(forall i,v i=u i)->(interpret v p<->interpret u p).
Proof.
 induction p as [a b|f a|f a b|f a b c|p ih q jh|p ih|p ih];intros v u eq;
 try solve[apply F.congr,hs_formula_denote_ext,eq].
 - cbn [interpret];now rewrite(ih _ _ eq),(jh _ _ eq).
 - cbn [interpret];now rewrite(ih _ _ eq).
 - cbn [interpret];apply R.all_ext;intro x;apply ih;intros [|i];[reflexivity|apply eq].
Qed.
Local Abbreviation ready:=(TableRecovery.ready M rho).
Lemma atom_row {n}(v:Fin n->point)t c d e xs p (w:ready v t c d e xs):
 holds v(Lookup.row c d(numeral(Table.id p))e) <-> J(hs_formula_denote M(E.valuation M rho xs)p).
Proof.
 destruct w as [tt [cc [dd ee]]];unfold Lookup.row,Lookup.template,Certificates.row,Certificates.factor,
  Certificates.index,Language.witness.
 cbn [Language.fm Language.tm F.read R.term_at Language.up Language.set Lookup.slots Nat.eqb].
 unfold Language.set,Lookup.slots;cbn [Nat.eqb R.term_at].
 transitivity(J(exists q,J(E.order M q(value v d)) /\ J(E.same M(value v d)(E.mult M rho q
   (TableRecovery.factor M rho(value v c)(value v(numeral(Table.id p)))(value v e)))))).
 { apply F.congr,R.ex_ext;intro q;rewrite !R.term_ren;reflexivity. }
 rewrite E.numeral_at,cc,dd,ee;split.
 - intros seen denied;apply seen;intros [q [_ row]];apply row;intro equal.
   apply denied,(proj1(TableRecovery.atomic M rho p xs q)),equal.
 - intros h search;apply h;intro hp;apply search;exists(num 0);split;apply F.unit.
   + exact I.
   + apply(proj2(TableRecovery.atomic M rho p xs _)),hp.
Qed.
Theorem read p:forall n(v:Fin n->point)t c d e xs,ready v t c d e xs ->
 (holds v(Reading.read t c d e p)<->interpret (E.valuation M rho xs)p).
Proof.
 induction p as [a b|f a|f a b|f a b h|p ih q jh|p ih|p ih];intros n v t c d e xs w;
 try solve[apply(atom_row v t c d e xs _ w)].
 - cbn [Reading.read F.read interpret];now rewrite(ih _ _ _ _ _ _ _ w),(jh _ _ _ _ _ _ _ w).
 - cbn [Reading.read F.read neg interpret];now rewrite(ih _ _ _ _ _ _ _ w).
 - cbn [Reading.read F.read interpret];split.
   + intros all x;pose(xx:=tag(E.object M x)).
     pose proof(proj1(ih _ _ _ _ _ _ _ (TableRecovery.under M rho _ _ _ _ _ _ w xx))
       (all xx(F.unit B _ (TableRecovery.top_ok M rho _ _ (proj1 w)xx))))as result.
     assert(agrees:forall i,E.valuation M rho (x::xs) i=hs_extend M x (E.valuation M rho xs)i)
       by (intros [|i];reflexivity).
     exact(proj1(interpret_ext p _ _ agrees)result).
   + intros all x _;apply(proj2(ih _ _ _ _ _ _ _ (TableRecovery.under M rho _ _ _ _ _ _ w x))).
     pose(y:=E.view M rho(fst x)).
     assert(agrees:forall i,E.valuation M rho (y::xs)i=hs_extend M y(E.valuation M rho xs)i)
       by (intros [|i];reflexivity).
     exact(proj2(interpret_ext p _ _ agrees)(all y)).
Qed.
Definition laws:=forall label p,axiom_formula TH label=Some p ->forall v,interpret v p.
Lemma admission g (auth:Inference.genuine g)(hm:laws):forall n(v:Fin n->point)t c d e xs,
 ready v t c d e xs -> holds v(Reading.test t c d e g).
Proof.
 induction g as [a|l ih h jh|g ih];intros n v t c d e xs w.
 - destruct auth as [label ax]. apply(proj2(read _ _ _ _ _ _ _ _ w)),(hm _ _ ax).
 - split;[apply(ih(proj1 auth))with(xs:=xs)|apply(jh(proj2 auth))with(xs:=xs)];exact w.
 - intros x _;apply(ih auth)with(xs:=E.view M rho(fst x)::xs);apply TableRecovery.under,w.
Qed.
Definition empty_environment (i:Fin 0):point:=match i with end.
Theorem from_reading g p (auth:Inference.genuine g)(hm:laws)
 (sentence:holds empty_environment (Reading.close g p)):interpret rho p.
Proof.
 pose(v:=empty_environment);fold v in sentence.
 specialize(sentence top period data).
 set(t:=@variable 3(fsucc(fsucc fzero)));set(c:=@variable 3(fsucc fzero));set(d:=@variable 3 fzero).
 set(env:=R.extend r(R.extend r(R.extend r v top)period)data).
 assert(w:ready env t c d zero [])by(repeat split;reflexivity).
 pose proof(proj1(read p _ _ _ _ _ _ _ w)(sentence(admission g auth hm _ _ _ _ _ _ _ w)))as seen.
 exact(proj1(interpret_ext p (E.valuation M rho []) rho ltac:(intros [|i];reflexivity))seen).
Qed.
Theorem from_r g p (auth:Inference.genuine g) (hm:laws)
 (pr:@derives 0 [](Reading.close g p)):interpret rho p.
Proof.
 pose(v:=fun i:Fin 0=>match i with end:point).
 pose proof(F.sound B r(E.congruent M rho)schemes _ _ pr v ltac:(intros a h;inversion h)) as sentence.
 exact(from_reading g p auth hm sentence).
Qed.
End Structure.
Print Assumptions schemes.
Print Assumptions read.
Print Assumptions from_r.
