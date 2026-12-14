From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Ports.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation tr := (trename fsucc).

Lemma child w e x Z (c:proves w(literal w certificate))
 (ee:proves w(cap w 1 e))(xx:proves w(cap w 0 x))
 (use:forall j(f:move w j)z,proves j(cap j 1 z)->proves j(update j(trename(ren f)e)(trename(ren f)x)z)->
   proves j(frename(ren f)Z)):proves w Z.
Proof.
 pose(a:=witness 24(V 1)(Algebra.update 22 23 24)).
 pose proof(read _ _ 22 1 (within 23(V 0)a) e (lhs(rhs(lhs(basis_of w c)))) ee)as h.
 pose proof(read _ _ 23 0 a x h xx)as ex.
 apply(ex_open w _ 24 (Both (Le(V 24)(V 1))(Algebra.update 22 23 24)) Z ex).
 intros j f z d;apply(use j f z);[unfold cap;rewrite <-(fields f 1);exact(lhs d)|].
 pose proof(rhs d)as ok;unfold update;erewrite fm_ext;[exact ok|regs].
Qed.
Lemma raised w e x z rho (c:proves w(literal w certificate))
 (ee:proves w(cap w 1 e))(xx:proves w(cap w 0 x))(zz:proves w(cap w 1 z))
 (edge:proves w(update w e x z))(old:Syntax.layout w e rho)(width:room w(S(length rho))) :
 Syntax.layout w z(x::rho).
Proof.
 pose(body:=Arr(Algebra.update 22 23 24)(Both(Physical.digit(V 24)(N 0)(V 23))Physical.copy)).
 pose proof(read _ _ 22 1 (within 23(V 0)(within 24(V 1)body)) e (rhs(rhs(lhs(basis_of w c)))) ee)as a.
 pose proof(read _ _ 23 0 (within 24(V 1)body) x a xx)as b.
 pose proof(read _ _ 24 1 body z b zz)as d.
 pose(projections:=mp d edge).
 intros [|i] hi;[split;[exact xx|exact(lhs projections)]|].
 cbn [length] in hi;assert(h:i<length rho) by lia;destruct(old i h)as [obj inrow];split;[exact obj|].
 pose(t:=at_slot rho i).
 pose(line:=within 26(V 0)(Arr(Physical.digit(V 22)(V 17)(V 26))(Physical.digit(V 24)(Next(V 17))(V 26)))).
 pose proof(read _ _ 17 12 (Arr(Le(Next(V 17))(V 12))line) (numeral i) (rhs projections) (width i ltac:(lia)))as cur.
 pose(next:=mp cur (width(S i)hi)).
 pose proof(read _ _ 26 0 (Arr(Physical.digit(V 22)(V 17)(V 26))(Physical.digit(V 24)(Next(V 17))(V 26))) t next obj)as step.
 exact(mp step inrow).
Qed.
Lemma box_get w a e x z (all:proves w(box w a e)) (xx:proves w(cap w 0 x))
 (zz:proves w(cap w 1 z))(u:proves w(update w e x z)):proves w(inc w a z).
Proof.
 pose(body:=Arr(Algebra.update 22 23 24)(Algebra.incidence 20 24)).
 pose proof(read _ _ 23 0 (within 24(V 1)body) x all xx)as h.
 exact(mp (read _ _ 24 1 body z h zz) u).
Qed.

Lemma box_intro w a e (use:forall j(f:move w j)x z,proves j(cap j 0 x)->proves j(cap j 1 z)->
 proves j(update j(trename(ren f)e)x z)->proves j(inc j(trename(ren f)a)z)):proves w(box w a e).
Proof.
 apply universal_intro,implication_intro,universal_intro,implication_intro,implication_intro.
 pose(bx:=cap(up w)0 v0). pose(j1:=World.extend w bx).
 pose(bz:=cap(up j1)1 v0). pose(j2:=World.extend j1 bz).
 pose(edge:=update j2 (tr(tr e))(tr v0)v0).
 pose(j:=World.push j2 edge).
 set(r:=fun i:Fin(dim w)=>fsucc(fsucc i)).
 assert(I:Moves.include (ctx w)(ctx j) r).
 { intros A ha;right;right;apply in_map_iff;exists(frename fsucc A);split;
   [apply Moves.form_comp;reflexivity|right;now apply in_map]. }
 assert(F:forall i,trename r(bank w i)=bank j i) by (intro;symmetry;apply Moves.term_comp;reflexivity).
 pose(m:=M w j r I F).
 pose proof(use j m (tr v0) v0) as op.
 change(derives (ctx j)(inc j (tr(tr a))v0)).
 replace(tr(tr a))with(trename r a) by (symmetry;apply Moves.term_comp;reflexivity).
 apply op.
 - apply hypothesis;right;right;left;reflexivity.
 - apply hypothesis;right;left;reflexivity.
 - change(proves j(update j(trename r e)(tr v0)v0)).
   rewrite <-(Moves.term_comp e fsucc fsucc r (fun _=>eq_refl));apply here_rule.
Qed.
