(** Classical encodings required by the three-relation query language.
    Every direction constructs a deduction in functional R. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch Contract.
Import FirstOrder FunctionalSyntax ListNotations.
Definition exchange {n} (A B:formula n) := forall G, derives G A <-> derives G B.
Lemma refl {n}(A:formula n):exchange A A.
Proof. firstorder. Qed.
Lemma chain {n}(A B C:formula n):exchange A B->exchange B C->exchange A C.
Proof. intros a b G;specialize(a G);specialize(b G);tauto. Qed.
Lemma arrow {n}(A B C D:formula n): exchange A C->exchange B D->
 exchange(implication A B)(implication C D).
Proof.
 intros ac bd G;split;intro f;apply implication_intro.
 - apply bd;eapply implication_elim;[apply under;exact f|apply ac,here_rule].
 - apply bd;eapply implication_elim;[apply under;exact f|apply ac,here_rule].
Qed.
Lemma no {n}(A B:formula n):exchange A B-> exchange(neg A)(neg B).
Proof. intro h;apply arrow;[exact h|apply refl]. Qed.
Lemma all {n}(A B:formula(S n)):exchange A B->exchange(universal A)(universal B).
Proof.
 intro ab. assert (mapall: forall (U V:formula(S n)), (forall J, derives J U->derives J V)->
     forall G, derives G(universal U)->derives G(universal V)).
 { intros U V cv G h. eapply implication_elim;[|exact h].
   apply implication_intro,universal_intro,cv.
   pose proof(universal_elim _ _ (frename(weak fsucc)U)(variable fzero)
     (here_rule (map(frename fsucc)G)(frename fsucc(universal U)))) as at0.
   now rewrite Branch.open_fresh in at0. }
 intro G;split;apply mapall;intro J;apply ab.
Qed.
Lemma both {n}(A B:formula n):exchange (neg(implication A(neg B)))(conjunction A B).
Proof.
 intro G;split;intro h.
 - apply conjunction_intro;apply classical,implication_intro.
   all: eapply implication_elim;[apply under;exact h|apply implication_intro,implication_intro].
   + eapply implication_elim;[apply under,under,here_rule|apply under,here_rule].
   + eapply implication_elim;[apply under,under,here_rule|apply here_rule].
 - apply implication_intro;eapply implication_elim.
   + eapply implication_elim;[apply here_rule|apply under;exact(conjunction_left _ _ _ _ h)].
   + apply under;exact(conjunction_right _ _ _ _ h).
Qed.
Lemma some {n}(D A:formula(S n)):
 exchange (neg(universal(implication D(neg A))))(existential(conjunction D A)).
Proof. intro G;split;[apply Contract.exists_write|apply Contract.exists_read]. Qed.
Lemma internal {n} (G:list(formula n)) A B : exchange A B -> derives G (FunctionalSyntax.iff A B).
Proof. intro h;apply conjunction_intro;apply implication_intro;[apply (proj1(h _))|apply (proj2(h _))];apply here_rule. Qed.
Print Assumptions some.
Print Assumptions internal.
