(** V takes (a,h) to (h,h). Both fields are admissible in the arithmetic
    assignment mechanism, including when neither field is a numeral. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Language.
From HierarchyTest Require Graphs CarrierLaw.
From ModelChoice Require Virtual.
From Algebraic Require Selection.
From ClosedCut Require Stopped Carrier Pair.
From GenRule Require Environment Rule.
From RankCut Require Import Arithmetic.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation L:=Selection.law.
Local Abbreviation lift:= (trename fsucc).
Local Abbreviation v0:= (variable fzero).
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Lemma full_coordinate {n} G (a h:term n)(nm:derives G(coordinate a h)):derives G(coordinate h h).
Proof. apply conjunction_intro;[apply conjunction_intro;exact(rhs(lhs nm))|apply(Graphs.full_admitted _ _ a);exact(rhs nm)]. Qed.
Theorem full {n} G (a h:term n)(nm:derives G(name a h)):derives G(name h h).
Proof. apply conjunction_intro;[exact(full_coordinate _ a h(lhs nm))|].
 eapply existential_elim;[exact(rhs nm)|].
 pose(F:=fun n (t:term n)=>existential(fits v0(lift t)(lift t))).
 assert(re:forall n (t:term n),frename fsucc(F n t)=F (S n)(lift t)).
 { intros;rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i)) (fun _=>eq_refl));
   unfold F;cbn [fsubst];rewrite fits_sub,Language.lift_tm;
   rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl));reflexivity. }
 match goal with |-derives ?J _=>change(derives J(frename fsucc(F n h)))end;rewrite (re n h);apply(existential_intro _ _ _ v0);unfold instantiate;rewrite fits_sub,!instance_shift_term.
 match goal with |-derives (?f::?D) _=>pose proof(here_rule D f)as bounds end.
 apply conjunction_intro;[exact(lhs bounds)|apply conjunction_intro;exact(rhs(rhs bounds))]. Qed.
Theorem unique {n} G (a h k:term n)(one:derives G(name a h))(two:derives G(name a k)):
 derives G(equal h k).
Proof. eapply CarrierLaw.unique;[exact(rhs(lhs one))|exact(rhs(lhs two))]. Qed.
Theorem fields {n} G (a h:term n)(nm:derives G(name a h)):derives G(conjunction(K a)(K h)).
Proof. eapply existential_elim;[exact(rhs nm)|]. assert(re:forall t:term n,frename fsucc(K t)=K(lift t)).
 { intros;unfold K,ClosedGen.Physical.guard;apply Virtual.test_ren. }
 change (frename fsucc(conjunction(K a)(K h))) with (conjunction(frename fsucc(K a))(frename fsucc(K h)));rewrite !re.
 match goal with |-derives (?f::?D) _=>pose proof(here_rule D f)as bounds end.
 apply conjunction_intro;apply(ClosedCut.Carrier.downward L _ v0);try exact(lhs(lhs bounds));
 [exact(lhs(rhs bounds))|exact(rhs(rhs bounds))]. Qed.
Theorem push {n} G d (a h w:term n)(closed:derives G(Virtual.closed Stopped.law))
 (nm:derives G(name a h))(word:derives G(Environment.word L d w)):
 derives G(Environment.word L (S(S d))(Pair.cons h(Pair.cons a w))).
Proof. pose proof(fields G a h nm)as paid;apply Environment.push;[exact closed|exact(rhs paid)|].
 apply Environment.push;[exact closed|exact(lhs paid)|exact word]. Qed.
Print Assumptions full.
Print Assumptions unique.
Print Assumptions push.
