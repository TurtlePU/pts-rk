(** Downward closure of a fixed additional unary condition in functional R. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Selector Standard.
From UniformTarget Require Cut.
From UniformReadback Require Boundary.
Import ListNotations FirstOrder FunctionalSyntax.

Record condition := {
  test : forall n, term n -> formula n;
  test_sub : forall n m (s:Fin n->term m) t,
    fsubst s (test n t) = test m (tsubst s t);
  test_ren : forall n m (r:Fin n->Fin m) t,
    frename r (test n t) = test m (trename r t)
}.
Arguments test _ {n} _.
Definition history (L:condition) {n} (g:term n) :=
 universal (implication (less_equal (variable fzero) (trename fsucc g))
   (test L (variable fzero))).
Definition good L {n} (g:term n) := conjunction (Selector.good g) (history L g).
Definition stop L {n} (g:term n) := conjunction (good L g) (neg (good L (successor g))).
Definition stopped L {n} : formula n := existential (stop L (variable fzero)).
Definition closed L {n} : formula n := universal (implication (good L (variable fzero))
 (good L (successor (variable fzero)))).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Lemma good_sub L {n m} (s:Fin n->term m) g :
 fsubst s (good L g)=good L (tsubst s g).
Proof.
 unfold good,history; cbn [fsubst tsubst]; now rewrite Cut.good_sub, lift_tm, test_sub.
Qed.
Lemma good_ren L {n m} (r:Fin n->Fin m) g :
 frename r (good L g)=good L (trename r g).
Proof.
 unfold good,history; cbn [frename trename]; now rewrite Cut.rename_good,Cut.lift_rename,test_ren.
Qed.
Lemma stop_sub L {n m} (s:Fin n->term m) g :
 fsubst s (stop L g)=stop L (tsubst s g).
Proof. unfold stop,neg;cbn [fsubst];now rewrite !good_sub. Qed.
Lemma stop_ren L {n m} (r:Fin n->Fin m) g :
 frename r (stop L g)=stop L (trename r g).
Proof. unfold stop,neg;cbn [frename];now rewrite !good_ren. Qed.
Lemma stopped_ren L {n m} (r:Fin n->Fin m) :
 frename r (stopped L)=stopped L.
Proof. unfold stopped;cbn [frename];now rewrite stop_ren. Qed.
Lemma closed_ren L {n m} (r:Fin n->Fin m) :
 frename r (closed L)=closed L.
Proof. unfold closed;cbn [frename];now rewrite !good_ren. Qed.

Theorem old_good L {n} G (g:term n) :
 derives G (good L g) -> derives G (Selector.good g).
Proof. exact (fun h => lhs h). Qed.
Lemma below L {n} G (g y:term n) (h:derives G(good L g)) (le:derives G(less_equal y g)) :
 derives G(test L y).
Proof.
 pose proof (universal_elim _ _ _ y (rhs h)) as law.
 unfold instantiate in law; cbn [fsubst tsubst fin_match] in law.
 rewrite instance_shift_term,test_sub in law;exact (mp law le).
Qed.
Theorem local L {n} G (g:term n) (h:derives G(good L g)) : derives G(test L g).
Proof. apply (below L G g g h),(Cut.reflexive G g (lhs h)). Qed.
Theorem down L {n} G (g y:term n) :
 derives G(good L g) -> derives G(less_equal y g) -> derives G(good L y).
Proof.
 assert (rule:derives G(implication (good L g)(implication(less_equal y g)(good L y)))).
 { apply implication_intro,implication_intro,conjunction_intro.
   - apply (Cut.down _ g);[apply (old_good L),under,here_rule|apply here_rule].
   - apply universal_intro,implication_intro.
     match goal with |- derives ?J _ => assert(h:derives J (good L(trename fsucc g))) end.
     { rewrite <-good_ren;apply hypothesis;right;right;left;reflexivity. }
     apply (below L _ _ _ h), (Cut.below_twice _ _ (trename fsucc y) _ (lhs h));
       [apply hypothesis;right;left;reflexivity|apply here_rule]. }
 intros h le;exact (mp (mp rule h) le).
Qed.

Definition standard L := forall n G k, @derives n G(test L(numeral k)).
Theorem all_standard L (ok:standard L) n G k : @derives n G(good L(numeral k)).
Proof.
 apply conjunction_intro;[apply Standard.all_standard|]. apply universal_intro,implication_intro.
 rewrite rename_numeral. eapply bound_cases;[apply here_rule|].
 intros i _.
 assert (I:forall t:term (S n), instantiate (test L (variable fzero)) t=test L t).
 { intro t; unfold instantiate; now rewrite test_sub. }
 rewrite <- I; eapply equality_replace;[apply eq_sym_rule,here_rule|].
 rewrite I;apply ok.
Qed.
Theorem above_standard L (ok:standard L) {n} G (g:term n) k
 (h:derives G(stop L g)) : derives G(less_equal(numeral k)g).
Proof.
 eapply disjunction_elim;[exact(Standard.compare_at G g k)| |apply here_rule].
 eapply bound_cases;[apply here_rule|]. intros i _.
 apply source_ex_falso;eapply implication_elim;[apply under,under;exact(rhs h)|].
 assert(I:forall t:term n,instantiate(good L(successor(variable fzero)))t=good L(successor t)).
 { intro t;unfold instantiate;now rewrite good_sub. }
 rewrite <-I;eapply equality_replace;[apply eq_sym_rule,here_rule|].
 rewrite I;exact(all_standard L ok _ _ (S i)).
Qed.
Theorem unique L {n} G (g h:term n) (left:derives G(stop L g)) (right:derives G(stop L h)) :
 derives G(equal g h).
Proof.
 assert(fell:forall x y:term n,derives G(stop L x)->derives G(stop L y)->derives G(less_equal y x)).
 { intros x y X Y. eapply disjunction_elim;[exact(Boundary.gap G x y (lhs(lhs X)))|apply here_rule|].
   apply source_ex_falso;eapply implication_elim;[apply under;exact(rhs X)|].
   apply(down L _ y);[apply under;exact(lhs Y)|apply here_rule]. }
 exact(Boundary.antisymmetric G h g (lhs(lhs right)) (fell _ _ right left)(fell _ _ left right)).
Qed.

Theorem old_at_stop L {n} G (g:term n) (old:derives G(Selector.boundary g))
 (past:derives G(history L g)) : derives G(stop L g).
Proof.
 apply conjunction_intro;[apply conjunction_intro;[exact(lhs old)|exact past]|].
 apply implication_intro;eapply implication_elim;[apply under;exact(rhs old)|apply (old_good L),here_rule].
Qed.
Theorem stop_old_iff L {n} G (g:term n) (new:derives G(stop L g)) :
 derives G(iff (Selector.boundary g) (neg(Selector.good(successor g)))).
Proof.
 apply conjunction_intro;apply implication_intro;[exact(rhs(here_rule _ _))|].
 apply conjunction_intro;[apply under;exact(lhs(lhs new))|apply here_rule].
Qed.
Lemma stopping L {n} G (g:term n) : derives G(stop L g)->derives G(stopped L).
Proof. intro h;apply(existential_intro _ _ _ g);unfold instantiate;now rewrite stop_sub. Qed.
Theorem split_exact L {n} G : @derives n G(iff(closed L)(neg(stopped L))).
Proof.
 apply conjunction_intro.
 - apply implication_intro,implication_intro;eapply existential_elim;[apply here_rule|].
   match goal with |- derives (?B::?J) _ => pose proof(here_rule J B)as b end.
   eapply implication_elim;[exact(rhs b)|].
   match goal with |- derives ?J _ => assert(cl:derives J (closed L)) end.
   { apply hypothesis;right;right;left;apply closed_ren. }
   pose proof(universal_elim _ _ _ (variable fzero) cl)as h;unfold instantiate in h;
     cbn [fsubst] in h;rewrite !good_sub in h;exact(mp h (lhs b)).
 - apply implication_intro,universal_intro,implication_intro,classical,implication_intro.
   eapply implication_elim;[|apply (stopping L _ (variable fzero)),conjunction_intro;[apply under,here_rule|apply here_rule]].
   apply hypothesis;right;right;left;cbn [neg frename];now rewrite stopped_ren.
Qed.
Print Assumptions all_standard.
Print Assumptions above_standard.
Print Assumptions unique.
Print Assumptions split_exact.
