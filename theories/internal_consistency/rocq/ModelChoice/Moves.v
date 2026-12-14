(** Renaming deductions when opening the finite block of selected parameters. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelSelection Require SearchBounded.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma term_comp {n} (t:term n) {m k} (f:Fin n->Fin m)(g:Fin m->Fin k) h
 (same:forall i,g(f i)=h i): trename g(trename f t)=trename h t.
Proof. induction t;cbn;congruence. Qed.
Lemma form_comp {n} (A:formula n) : forall m k (f:Fin n->Fin m)(g:Fin m->Fin k) h,
 (forall i,g(f i)=h i)->frename g(frename f A)=frename h A.
Proof.
 induction A;intros m k f g h same;cbn;f_equal;auto using term_comp.
 all:apply IHA;intro i;dependent elimination i;cbn [weak fin_match];[reflexivity|f_equal;auto].
all: apply same.
Qed.
Lemma term_id {n} (t:term n) (r:Fin n->Fin n)(id:forall i,r i=i) : trename r t=t.
Proof. induction t;cbn;congruence. Qed.
Lemma form_id {n} (A:formula n) : forall r:Fin n->Fin n,(forall i,r i=i)->frename r A=A.
Proof. induction A;intros;cbn;f_equal;auto using term_id.
 all:apply IHA;intro i;dependent elimination i;cbn [weak fin_match];[reflexivity|f_equal;apply H]. Qed.
Lemma lift_form {n m} (r:Fin n->Fin m) A :
 frename(weak r)(frename fsucc A)=frename fsucc(frename r A).
Proof. transitivity(frename(fun i=>fsucc(r i))A);[|symmetry];apply form_comp;reflexivity. Qed.
Lemma inst_ren {n m} (r:Fin n->Fin m) A t :
 frename r(instantiate A t)=instantiate(frename(weak r)A)(trename r t).
Proof. unfold instantiate;apply SearchBounded.formula_square;intro i;dependent elimination i;reflexivity. Qed.
Lemma ax_ren {n m} (r:Fin n->Fin m) A : axiom A -> axiom(frename r A).
Proof.
 intros ax;destruct ax;cbn [frename trename neg];rewrite ?rename_numeral;try constructor;auto.
 change (axiom(universal(implication(less_equal (variable fzero)(numeral k))
   (frename(weak r)(choices(variable fzero)(seq 0 (S k))))))).
 assert (K:forall xs, frename (weak r)(choices(variable fzero)xs)=choices(variable fzero)xs).
 { induction xs;[reflexivity|]. cbn [choices flat_disjunction map fold_right neg frename trename].
   change (implication (neg(equal(variable fzero)(trename(weak r)(numeral a))))
     (frename(weak r)(choices(variable fzero)xs))=implication (neg(equal(variable fzero)(numeral a))) (choices(variable fzero)xs)).
   now rewrite rename_numeral,IHxs. }
 rewrite K;constructor.
 cbn [frename flat_disjunction fold_right neg trename];rewrite !rename_numeral;constructor.
Qed.
Definition include {n m} (G:list(formula n))(J:list(formula m))(r:Fin n->Fin m) :=
 forall A, In A G -> In(frename r A)J.
Lemma more {n m} G J (r:Fin n->Fin m) A : include G J r -> include(A::G)(frename r A::J)r.
Proof. intros h a [<-|ha];[now left|right;auto]. Qed.
Lemma fresh {n m} G J (r:Fin n->Fin m) : include G J r ->
 include(map(frename fsucc)G)(map(frename fsucc)J)(weak r).
Proof. intros h A ha;apply in_map_iff in ha as [B [<- hb]];rewrite lift_form;apply in_map,h,hb. Qed.
Theorem proof {n} G (A:formula n)(d:derives G A) : forall m (r:Fin n->Fin m) J,
 include G J r -> derives J(frename r A).
Proof.
 induction d;intros m r J inc;cbn [frename].
 - apply hypothesis,inc;assumption.
 - apply theory,ax_ren;assumption.
 - apply implication_intro,IHd,more,inc.
 - eapply implication_elim;[apply IHd1|apply IHd2];exact inc.
 - apply conjunction_intro;[apply IHd1|apply IHd2];exact inc.
 - eapply conjunction_left,IHd;exact inc.
 - eapply conjunction_right,IHd;exact inc.
 - apply disjunction_left,IHd,inc.
 - apply disjunction_right,IHd,inc.
 - eapply disjunction_elim;[apply IHd1,inc|apply IHd2,more,inc|apply IHd3,more,inc].
 - apply universal_intro,IHd,fresh,inc.
 - rewrite inst_ren;eapply universal_elim,IHd,inc.
 - eapply existential_intro;rewrite <-inst_ren;apply IHd,inc.
 - eapply existential_elim;[apply IHd1,inc|rewrite <-lift_form;apply IHd2,more,fresh,inc].
 - apply classical,IHd,inc.
 - apply equality_refl.
 - rewrite inst_ren;eapply equality_replace;[apply IHd1,inc|rewrite <-inst_ren;apply IHd2,inc].
Qed.
