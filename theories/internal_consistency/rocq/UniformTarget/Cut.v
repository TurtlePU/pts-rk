(** The arithmetic cut used on the successor-closed side of the selector.
    All arithmetic and order deductions take place in the functional R calculus. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Selector.
Import ListNotations FirstOrder FunctionalSyntax.

Local Definition lhs {n G} {a b : formula n} (d : derives G (conjunction a b)) :=
  conjunction_left n G a b d.
Local Definition rhs {n G} {a b : formula n} (d : derives G (conjunction a b)) :=
  conjunction_right n G a b d.
Local Definition mp {n G} {a b : formula n} (d : derives G (implication a b)) :=
  implication_elim n G a b d.
Fixpoint in_term (i : nat) (t : expr) :=
  match t with V j => Nat.eqb i j | N _ => false | Next u => in_term i u
  | Plus u v | Times u v => orb (in_term i u) (in_term i v) end.
Fixpoint free (i : nat) (s : stmt) :=
  match s with Eq t u | Le t u => orb (in_term i t) (in_term i u) | Bot => false
  | Both a b | Either a b | Arr a b => orb (free i a) (free i b)
  | All j b | Ex j b => if Nat.eqb i j then false else free i b end.
Lemma tm_free {n} t (e v : nat -> term n) :
  (forall i, in_term i t = true -> e i = v i) -> tm e t = tm v t.
Proof.
  induction t; cbn; intros same; try reflexivity.
  - apply same, Nat.eqb_refl.
  - now f_equal; apply IHt.
  - f_equal; [apply IHt1|apply IHt2]; intros; apply same, Bool.orb_true_iff; auto.
  - f_equal; [apply IHt1|apply IHt2]; intros; apply same, Bool.orb_true_iff; auto.
Qed.
Lemma fm_free {n} s (e v : nat -> term n) :
  (forall i, free i s = true -> e i = v i) -> fm e s = fm v s.
Proof.
  revert n e v; induction s; intros d e v same; cbn in *; try reflexivity; f_equal.
  all: first [apply tm_free; intros; apply same, Bool.orb_true_iff; solve [auto]
             |apply IHs1; intros; apply same, Bool.orb_true_iff; solve [auto]
             |apply IHs2; intros; apply same, Bool.orb_true_iff; solve [auto]
             |apply IHs; intros j used; unfold up,set; destruct (Nat.eqb j i) eqn:E;
               [reflexivity|f_equal; apply same; now rewrite E]].
Qed.
Local Definition loc {n} (x : term n) := fm (valuation x) local.
Lemma local_good {n} G (x : term n) : derives G (good x) -> derives G (loc x).
Proof. exact (@lhs _ _ _ _). Qed.
Lemma below_local {n} G (x y : term n) (d : derives G (good x)) (le : derives G (less_equal y x)) :
  derives G (loc y).
Proof.
  assert (names : loc y = fm (set (valuation x) 0 y) local).
  { apply fm_free. intros i hit. unfold valuation,set,empty.
    destruct (Nat.eqb i 0); [now destruct (Nat.eqb i 11)|]. destruct (Nat.eqb i 11) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E; subst. discriminate hit. }
  rewrite names. exact (mp (all_read G (valuation x) 0 (Arr (Le (V 0) (V 11)) local) y (rhs d)) le).
Qed.
Lemma reflexive {n} G (x : term n) (d : derives G (good x)) : derives G (less_equal x x).
Proof. exact (lhs (lhs (local_good G x d))). Qed.
Lemma compare_at {n} G (x y : term n) (d : derives G (good x)) :
  derives G (disjunction (less_equal y x) (less_equal x y)).
Proof. exact (all_read G (valuation x) 12 (Either (Le (V 12) (V 0)) (Le (V 0) (V 12))) y (lhs (rhs (rhs (rhs (lhs (local_good G x d))))))). Qed.
Lemma below_twice {n} G (x y z : term n) (d : derives G (good x))
  (yx : derives G (less_equal y x)) (zy : derives G (less_equal z y)) :
  derives G (less_equal z x).
Proof.
  pose proof (mp (all_read G (valuation x) 12 (Arr (Le (V 12) (V 0)) (within 13 (V 12) (Le (V 13) (V 0)))) y (lhs (rhs (lhs (local_good G x d))))) yx) as h.
  exact (mp (all_read G (set (valuation x) 12 y) 13 (Arr (Le (V 13) (V 12)) (Le (V 13) (V 0))) z h) zy).
Qed.
Lemma lift_rename {n m} (f : Fin n -> Fin m) (t : term n) :
  trename (weak f) (trename fsucc t) = trename fsucc (trename f t).
Proof. induction t; cbn; congruence. Qed.
Lemma template_ren s {n m} (f : Fin n -> Fin m) e v :
  (forall i, trename f (e i) = v i) -> frename f (fm e s) = fm v s.
Proof.
  assert (tr : forall n m (f : Fin n -> Fin m) e v,
    (forall i, trename f (e i) = v i) -> forall t, trename f (tm e t) = tm v t).
  { intros d k r t u E a. induction a; cbn; try congruence; auto using rename_numeral. }
  revert n m f e v. induction s as [a b | a b | | a A b B|a A b B|a A b B|i a A|i a A];
    intros n m f e v E; cbn [fm frename]; try reflexivity; f_equal; auto.
  all: apply A; intro j; unfold up,set; destruct (Nat.eqb j i); [reflexivity|now rewrite lift_rename,E].
Qed.
Lemma rename_good {n m} (f : Fin n -> Fin m) x : frename f (good x) = good (trename f x).
Proof.
  apply template_ren. intro i. unfold valuation,set,empty; destruct (Nat.eqb i 11), (Nat.eqb i 0); reflexivity.
Qed.

Lemma local_at {n} e (x : term n) : e 0 = x -> fm e local = loc x.
Proof.
  intro assign. apply fm_free. intros i read.
  assert (idx : i = 0).
  { do 16 (destruct i as [|i]; [first [reflexivity|discriminate read]|]). discriminate read. }
  now subst.
Qed.
Lemma down_rule {n} G (x y : term n) :
  derives G (implication (good x) (implication (less_equal y x) (good y))).
Proof.
  apply implication_intro, implication_intro, conjunction_intro.
  - apply (below_local _ x); [apply under, here_rule|apply here_rule].
  - apply universal_intro, implication_intro.
    rewrite local_at with (x:=variable fzero) by reflexivity.
    apply (below_local _ (trename fsucc x)); [|eapply below_twice with (y:=trename fsucc y)].
    all: first [rewrite <-rename_good; apply hypothesis; right;right;left;reflexivity|
      apply hypothesis; right;left;reflexivity|apply here_rule].
Qed.
Lemma down {n} G (x y : term n) : derives G (good x) -> derives G (less_equal y x) -> derives G (good y).
Proof. intros a b; exact (mp (mp (down_rule G x y) a) b). Qed.

Definition laws {n} (x y : term n) : formula n :=
  conjunction (neg (equal (successor x) zero))
  (conjunction (implication (equal (successor x) (successor y)) (equal x y))
  (conjunction (equal (addition x zero) x)
  (conjunction (equal (addition x (successor y)) (successor (addition x y)))
  (conjunction (equal (multiplication x zero) zero)
               (equal (multiplication x (successor y)) (addition (multiplication x y) x)))))).
Local Definition arithmetic_content := Both
  (Either (Eq(V 12)(N 0))(witness 14 (V 0) (Eq(Next(V 14))(V 12))))
  (within 13 (V 0) (arv(V 12)(V 13))).
Lemma at_bound {n} G (b x y : term n) (d : derives G (good b))
  (px : derives G (less_equal x b)) (py : derives G (less_equal y b)) : derives G (laws x y).
Proof.
  pose proof (lhs (rhs (local_good G b d))) as h.
  pose proof (mp (all_read G (valuation b) 12 (Arr (Le (V 12) (V 0)) arithmetic_content) x h) px) as ax.
  exact (mp (all_read G (set (valuation b) 12 x) 13 (Arr (Le (V 13) (V 0)) (arv (V 12) (V 13))) y (rhs ax)) py).
Qed.
Lemma pair_laws {n} G (x y : term n) (gx : derives G (good x)) (gy : derives G (good y)) :
  derives G (laws x y).
Proof.
  eapply disjunction_elim; [exact (compare_at G x y gx)| |].
  - apply (at_bound _ x); [exact (under _ _ _ gx)|apply under,reflexive,gx|apply here_rule].
  - apply (at_bound _ y); [exact (under _ _ _ gy)|apply here_rule|apply under,reflexive,gy].
Qed.
Print Assumptions down.
Print Assumptions pair_laws.

Lemma good_sub {n m} (f : Fin n -> term m) x : fsubst f (good x) = good (tsubst f x).
Proof. apply fm_sub. intro i. unfold valuation,set,empty; destruct (Nat.eqb i 11), (Nat.eqb i 0); reflexivity. Qed.
Definition predecessor {n} (x : term n) := existential (conjunction (good (variable fzero))
  (equal (successor (variable fzero)) (trename fsucc x))).
Lemma pred_write {n} G (x z : term n) : derives G (good z) -> derives G (equal (successor z) x) ->
  derives G (predecessor x).
Proof.
  intros gz sz. eapply existential_intro with (t:=z). unfold instantiate.
  change (derives G (conjunction (fsubst (fin_match z variable) (good (variable fzero)))
    (equal (successor z) (tsubst (fin_match z variable) (trename fsucc x))))).
  rewrite good_sub, instance_shift_term. now apply conjunction_intro.
Qed.
Lemma predecessor_ren {n m} (f : Fin n -> Fin m) x : frename f (predecessor x) = predecessor (trename f x).
Proof. unfold predecessor. cbn [frename]. rewrite rename_good. cbn [trename weak fin_match]. now rewrite lift_rename. Qed.
Lemma predecessor_rule {n} G (x : term n) :
  derives G (implication (good x) (disjunction (equal x zero) (predecessor x))).
Proof.
  apply implication_intro. pose (D := good x::G). pose proof (here_rule G (good x)) as gx.
  pose proof (lhs (rhs (local_good D x gx))) as h.
  pose proof (lhs (mp (all_read D (valuation x) 12 (Arr (Le (V 12) (V 0)) arithmetic_content) x h)
    (reflexive D x gx))) as split.
  eapply disjunction_elim; [exact split|apply disjunction_left,here_rule|apply disjunction_right].
  eapply existential_elim; [apply here_rule|]. rewrite predecessor_ren.
  apply (pred_write _ _ (variable fzero)); [apply (down _ (trename fsucc x))|eapply conjunction_right; apply here_rule].
  - rewrite <-rename_good. apply hypothesis; right;right;left;reflexivity.
  - eapply conjunction_left; apply here_rule.
Qed.
Definition closure {n} : formula n := universal (implication (good (variable fzero)) (good (successor (variable fzero)))).
Lemma advance {n} G (x : term n) (p : derives G closure) (g : derives G (good x)) : derives G (good (successor x)).
Proof.
  pose proof (universal_elim _ G _ x p) as h.
  unfold instantiate in h. change (derives G (implication (fsubst (fin_match x variable) (good (variable fzero)))
    (fsubst (fin_match x variable) (good (successor (variable fzero)))))) in h.
  rewrite !good_sub in h. exact (mp h g).
Qed.
Print Assumptions predecessor_rule.
Print Assumptions advance.
