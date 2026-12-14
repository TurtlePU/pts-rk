(** In an R model extending the numerals, three particular arguments of
    the existing sentence read a specified H structure. Quantification
    over the diagram is surjective onto the entire H carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Import Theories HSetSemantics HSetoidSemantics HModelCompleteness.
From Uniform Require Language Certificates FiniteTable.
From ModelData Require Lookup.
From ModelTruth Require Table.
From FiniteReflection Require Reading Inference.
From CutTransfer Require Prefix.
From Pi1Limits Require FirstOrderModel TableExtension.
Import FirstOrder FunctionalSyntax ListNotations.
Module R:=FirstOrderModel. Module E:=TableExtension. Module H:=Hw.Syntax.
Unset Implicit Arguments.

Section Structure.
Variable M:h_setoid_structure.
Variable rho:hs_valuation M.
Local Abbreviation r:=(E.model M rho).
Local Abbreviation point:=(E.point M).
Local Abbreviation tag:=(E.tag M).
Local Abbreviation num:=(fun i=>tag(E.digit M i)).
Local Abbreviation top:=(tag(E.last M)).
Local Abbreviation period:=(tag(E.period M)).
Local Abbreviation data:=(E.bit M True).
Local Abbreviation at_term:=(R.term_at r).
Local Abbreviation at_formula:=(R.formula_at r).
Local Abbreviation eqv:=(E.same M).
Local Abbreviation plus:=(E.add M rho).
Local Abbreviation times:=(E.mult M rho).
Local Abbreviation next:=(E.succ M).
Definition factor c i e:=next(times(next(plus(times(plus i e)(plus i e))i))c).
Lemma lookup {n} (v:Fin n->point) c d i e:
 at_formula v(Lookup.row c d i e) <->
 exists q,E.order M q(at_term v d) /\ eqv(at_term v d)(times q(factor (at_term v c)(at_term v i)(at_term v e))).
Proof.
 unfold Lookup.row,Lookup.template,Certificates.row,Certificates.factor,Certificates.index,Language.witness.
 cbn [Language.fm Language.tm R.formula_at R.term_at Language.up Language.set Lookup.slots Nat.eqb].
 unfold Language.set,Lookup.slots;cbn [Nat.eqb R.term_at].
 apply R.ex_ext;intro q;unfold factor;rewrite !R.term_ren;reflexivity.
Qed.
Lemma atomic p xs q :
 eqv data(times q(factor period(num(Table.id p))(E.environment M xs))) <->
 hs_formula_denote M (E.valuation M rho xs) p.
Proof.
 destruct xs as [|x xs].
 - change((E.truth M=E.truth M /\ (E.truth M=E.truth M ->
   (True <-> exists j,S(FiniteTable.address (Table.id p) 0)=S(FiniteTable.address j 0) /\ E.query M rho j [])))
   <-> hs_formula_denote M(E.valuation M rho [])p).
   split.
   + intros [_ read];destruct(proj1(read eq_refl)I)as [j [code hit]].
     apply Nat.succ_inj,FiniteTable.address_inj in code;destruct code as [<- _].
     unfold E.query in hit;now rewrite Table.decode_id in hit.
   + intro yes;split;[reflexivity|intros _;split;[intros|auto]].
     exists(Table.id p);split;[reflexivity|unfold E.query;now rewrite Table.decode_id].
 - change((E.truth M=E.truth M /\ (E.truth M=E.truth M -> (True <-> E.query M rho (Table.id p)(x::xs))))
     <-> hs_formula_denote M(E.valuation M rho (x::xs))p).
   unfold E.query;rewrite Table.decode_id;tauto.
Qed.
Definition ready {n}(v:Fin n->point) t c d e xs:=
 at_term v t=top /\ at_term v c=period /\ at_term v d=data /\ at_term v e=E.environment M xs.
Lemma under {n}(v:Fin n->point) t c d e xs
 (w:ready v t c d e xs) x:
 ready (R.extend r v x)(Reading.raise t)(Reading.raise c)(Reading.raise d)
 (Reading.push(Reading.raise t)(variable fzero)(Reading.raise e))(E.view M rho(fst x)::xs).
Proof.
 destruct w as [tt [cc [dd ee]]];unfold ready,Reading.raise,Reading.push;
 cbn [R.term_at];rewrite !R.term_ren.
 change(at_term v t=top /\ at_term v c=period /\ at_term v d=data /\
   plus x(times(at_term v e)(next(at_term v t)))=E.environment M(E.view M rho(fst x)::xs)).
 rewrite tt,cc,dd,ee;repeat split;destruct xs;destruct x as [tkn pr];destruct tkn;reflexivity.
Qed.
Lemma top_ok {n}(v:Fin n->point) t (eq:at_term v t=top)x:
 at_formula(R.extend r v x)(less_equal(variable fzero)(Reading.raise t)).
Proof.
 change(E.order M x(at_term(R.extend r v x)(trename fsucc t))).
 rewrite R.term_ren;change(E.order M x(at_term v t));rewrite eq;destruct x as [tk pr];now destruct tk.
Qed.

Lemma atom_row {n}(v:Fin n->point)t c d e xs p (w:ready v t c d e xs):
 at_formula v(Lookup.row c d(numeral(Table.id p))e) <-> hs_formula_denote M(E.valuation M rho xs)p.
Proof.
 destruct w as [tt [cc [dd ee]]];rewrite lookup,E.numeral_at,cc,dd,ee;split.
 - intros [q [_ hit]];apply(atomic p xs q),hit.
 - intro hit;exists(num 0);split;[exact I|apply(atomic p xs),hit].
Qed.
Theorem read p:forall n(v:Fin n->point)t c d e xs,ready v t c d e xs ->
 (at_formula v(Reading.read t c d e p)<->hs_formula_denote M(E.valuation M rho xs)p).
Proof.
 induction p as [a b|f a|f a b|f a b h|p ih q jh|p ih|p ih];intros n v t c d e xs w;
 try solve[apply(atom_row v t c d e xs _ w)].
 - cbn [Reading.read R.formula_at hs_formula_denote].
   now rewrite(ih _ _ _ _ _ _ _ w),(jh _ _ _ _ _ _ _ w).
 - cbn [Reading.read R.formula_at neg hs_formula_denote];now rewrite(ih _ _ _ _ _ _ _ w).
 - cbn [Reading.read R.formula_at hs_formula_denote];split.
   + intros all x;pose(xx:=tag(E.object M x)).
     pose proof(proj1(ih _ _ _ _ _ _ _ (under _ _ _ _ _ _ w xx))(all xx(top_ok _ _ (proj1 w)xx)))as result.
     assert(agrees:forall i,E.valuation M rho (x::xs) i=hs_extend M x (E.valuation M rho xs)i)
       by (intros [|i];reflexivity).
     exact(proj1(hs_formula_denote_ext M _ _ p agrees)result).
   + intros all x _;apply(proj2(ih _ _ _ _ _ _ _ (under _ _ _ _ _ _ w x))).
     pose(y:=E.view M rho(fst x)).
     assert(agrees:forall i,E.valuation M rho (y::xs)i=hs_extend M y(E.valuation M rho xs)i)
       by (intros [|i];reflexivity).
     exact(proj2(hs_formula_denote_ext M _ _ p agrees)(all y)).
Qed.
Lemma admission g (auth:Inference.genuine g)(hm:hs_model M):forall n(v:Fin n->point)t c d e xs,
 ready v t c d e xs -> at_formula v(Reading.test t c d e g).
Proof.
 induction g as [a|l ih h jh|g ih];intros n v t c d e xs w.
 - destruct auth as [label ax]. apply(proj2(read _ _ _ _ _ _ _ _ w)),(hm _ _ ax).
 - split;[apply(ih(proj1 auth))with(xs:=xs)|apply(jh(proj2 auth))with(xs:=xs)];exact w.
 - intros x _;apply(ih auth)with(xs:=E.view M rho(fst x)::xs);apply under,w.
Qed.

Theorem recovery (classic:h_classical) g p (auth:Inference.genuine g) (hm:hs_model M)
 (proof:@derives 0 [] (Reading.close g p)):hs_formula_denote M rho p.
Proof.
 pose(v:=fun i:Fin 0=>match i with end:point).
 pose proof(R.sound r(E.congruent M rho)(E.schemes M rho) classic _ _ proof v
   ltac:(intros a h;inversion h)) as sentence.
 specialize(sentence top period data).
 set(t:=@variable 3(fsucc(fsucc fzero)));set(c:=@variable 3(fsucc fzero));set(d:=@variable 3 fzero).
 set(env:=R.extend r(R.extend r(R.extend r v top)period)data).
 assert(w:ready env t c d zero [])by(repeat split;reflexivity).
 pose proof(proj1(read p _ _ _ _ _ _ _ w)
   (sentence(admission g auth hm _ _ _ _ _ _ _ w)))as seen.
 assert(eq:forall i,E.valuation M rho [] i=rho i)by(intros [|i];unfold E.valuation;cbn;reflexivity).
 exact(proj1(hs_formula_denote_ext M _ _ p eq)seen).
Qed.
End Structure.

Theorem to_h (classic:h_classical) b p (wf:formula_wf TH p=true)(closed_p:H.closed p=true)
 (proof:@derives 0 [](Reading.close(Prefix.stage b)p)):Provable TH p.
Proof. apply(@h_model_semantic_completeness classic p wf closed_p);intros M hm rho.
 exact(recovery M rho classic _ _ (Prefix.genuine b) hm proof). Qed.
Print Assumptions read.
Print Assumptions recovery.
Print Assumptions to_h.
