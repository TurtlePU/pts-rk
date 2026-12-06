(** The endpoint is unique in the project's primitive order, even when the
    ambient structure is not linearly ordered. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates Selector Standard.
From UniformTarget Require Cut.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs d := (conjunction_left _ _ _ _ d).
Local Abbreviation rhs d := (conjunction_right _ _ _ _ d).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Definition stopped {n}:formula n:=existential(boundary(variable fzero)).
Lemma boundary_sub {n k} (f:Fin n->term k) x:
 fsubst f(boundary x)=boundary(tsubst f x).
Proof. unfold boundary,neg;cbn [fsubst];rewrite !Cut.good_sub;reflexivity. Qed.
Lemma stopping {n} G (g:term n): derives G(boundary g)->derives G stopped.
Proof. intro B;apply(existential_intro _ _ _ g);unfold instantiate;rewrite boundary_sub;exact B. Qed.
Lemma level_from_good {n} G (g:term n) (d:derives G(good g)):
 derives G(existential(level(trename fsucc g)(variable fzero))).
Proof.
 pose proof(rhs(rhs(Cut.local_good G g d)))as E.
 change(derives G(existential(fm(up (valuation g)1)level_template)))in E.
 exact E.
Qed.
Lemma no_standard_boundary {n} G (g:term n) k (h:derives G(boundary g)):
 derives G(neg(less_equal g(numeral k))).
Proof.
 apply implication_intro;apply(bound_cases _ k g);[apply here_rule|].
 intros i _.
 pose(A:=good(successor(variable (@fzero n)))).
 assert(E:forall x:term n,instantiate A x=good(successor x)).
 { intro x;unfold instantiate,A;rewrite Cut.good_sub;reflexivity. }
 eapply implication_elim;[exact(under _ _ _ (under _ _ _ (rhs h)))|].
 rewrite <-E; eapply equality_replace;[apply eq_sym_rule,here_rule|].
 rewrite E;exact(all_standard _ _ (S i)).
Qed.
Lemma above_standard {n} G (g:term n) k (h:derives G(boundary g)):
 derives G(less_equal(numeral(S k))g).
Proof.
 eapply disjunction_elim;[exact(Standard.no_gap G g k)| |apply here_rule].
 apply source_ex_falso;eapply implication_elim;[apply under, (no_standard_boundary G g k h)|apply here_rule].
Qed.
Lemma gap {n} G (x y:term n) (d:derives G(good x)):
 derives G(disjunction(less_equal y x)(less_equal(successor x)y)).
Proof. exact(all_read G(valuation x)12 (Either(Le(V 12)(V 0))(Le(Next(V 0))(V 12)))y
 (lhs(rhs(rhs(lhs(Cut.local_good G x d)))))). Qed.
Lemma antisymmetric {n} G (x y:term n)(d:derives G(good x))
 (a:derives G(less_equal y x))(b:derives G(less_equal x y)):derives G(equal y x).
Proof.
 pose(H:=rhs(rhs(rhs(rhs(lhs(Cut.local_good G x d)))))).
 exact(mp(mp(all_read G(valuation x)12
 (Arr(Le(V 12)(V 0))(Arr(Le(V 0)(V 12))(Eq(V 12)(V 0))))y H) a)b).
Qed.
Lemma unique {n} G (g h:term n)(left:derives G(boundary g))(right:derives G(boundary h)):
 derives G(equal g h).
Proof.
 assert(fell:forall (x y:term n),derives G(boundary x)->derives G(boundary y)->derives G(less_equal y x)).
 { intros x y X Y. eapply disjunction_elim;[exact(gap G x y (lhs X))|apply here_rule|].
   apply source_ex_falso;eapply implication_elim;[apply under;exact(rhs X)|].
   apply(Cut.down _ y);[apply under;exact(lhs Y)|apply here_rule]. }
 exact(antisymmetric G h g (lhs right) (fell _ _ right left)(fell _ _ left right)).
Qed.
Lemma stopped_ren {m n} (f:Fin m->Fin n) : frename f stopped=stopped.
Proof. unfold stopped,boundary,neg;cbn [frename];rewrite !Cut.rename_good;reflexivity. Qed.
Lemma closure_ren {m n} (f:Fin m->Fin n) : frename f Cut.closure=Cut.closure.
Proof. unfold Cut.closure;cbn [frename];rewrite !Cut.rename_good;reflexivity. Qed.
Lemma unless_stopped {n} G : @derives n G(implication(neg stopped)Cut.closure).
Proof.
 apply implication_intro,universal_intro,implication_intro,classical,implication_intro.
 eapply (implication_elim _ _ (@stopped(S n))).
 - apply hypothesis;right;right;left;cbn [frename neg];now rewrite stopped_ren.
 - apply(stopping _ (variable fzero)),conjunction_intro;[apply under,here_rule|apply here_rule].
Qed.
Lemma closure_refutes {n} G : @derives n G(implication Cut.closure(neg stopped)).
Proof.
 apply implication_intro,implication_intro;eapply existential_elim;[apply here_rule|].
 cbn [frename]. eapply implication_elim;[exact(rhs(here_rule _ (boundary(variable fzero))))|].
 apply Cut.advance;[apply hypothesis;right;right;left;apply closure_ren|exact(lhs(here_rule _ _))].
Qed.
Theorem split_exact : derives [] (iff closed_branch(neg finite_branch)).
Proof. apply conjunction_intro;[apply closure_refutes|apply unless_stopped]. Qed.
Lemma finite_or_closed {n} G: @derives n G(disjunction stopped Cut.closure).
Proof.
 apply classical,implication_intro.
 pose(B:=disjunction (@stopped n)Cut.closure).
 pose(H:=here_rule G(neg B)). eapply implication_elim;[exact H|apply disjunction_right].
 eapply implication_elim;[apply unless_stopped|apply implication_intro].
 eapply implication_elim;[apply under;exact H|apply disjunction_left,here_rule].
Qed.
Print Assumptions level_from_good.
Print Assumptions above_standard.
Print Assumptions unique.
Print Assumptions finite_or_closed.
