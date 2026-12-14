(** Membership induction for each H-definable predicate. The regular class
    argument follows Pakhomov, section 5, in the answer-relative semantics. *)
From Hw Require Import Syntax Theories HSetoidSemantics HInterpretation RelationalInterpretation.
From Pi1Limits Require RelativeR RelativeRecovery RelativeHLogic RelativeDomain RelativeCardSets ForwardInduction.
Unset Implicit Arguments.
Section Classes.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation definable := (RelativeCardSets.definable B M).
Local Abbreviation separate := (RelativeCardSets.separation B M hm).
Local Abbreviation hierarchy := (RelativeCardSets.hierarchy B M hm).

Definition minimal x b := R x b /\ forall y, R y x -> R y b -> B.
Definition regular a := forall b, sub b a -> forall c, R c b -> J (exists x, minimal x b).
Definition founded a := (RelativeDomain.transitive B M (V a) /\ sub a (V a)) /\ regular (V a).
Definition founded_formula :=
  And (And (instantiate1 h_transitive_template (vh (Var 0))) (subset (Var 0) (vh (Var 0))))
      (instantiate1 ForwardInduction.regularity (vh (Var 0))).

Lemma regular_reads v : reads v ForwardInduction.regularity <-> regular (v 0).
Proof.
  split.
  - intros all b hb c hc reject.
    specialize (all b hb). assert (some : reads (hs_extend M b v) (Ex (mem (Var 0) (Var 1)))).
    { apply RelativeHLogic.existential, RelativeR.unit. now exists c. }
    specialize (all some). apply RelativeHLogic.existential in all. apply all.
    intros [x spec]. apply reject. exists x. apply RelativeHLogic.conjunction in spec. exact spec.
  - intros law b hb some. apply RelativeHLogic.existential in some.
    apply RelativeHLogic.existential. intro reject. apply some. intros [c hc].
    apply (law b hb c hc). intros [x spec]. apply reject. exists x. apply RelativeHLogic.conjunction. exact spec.
Qed.
Lemma founded_reads v : reads v founded_formula <-> founded (v 0).
Proof.
  unfold founded_formula, founded. rewrite !RelativeHLogic.conjunction.
  rewrite (RelativeHLogic.at_slot B M h_transitive_template eq_refl),
          (RelativeHLogic.at_slot B M ForwardInduction.regularity eq_refl),regular_reads.
  reflexivity.
Qed.
Lemma founded_def : definable founded.
Proof. exists founded_formula,(fun _ => hs_default M). split; [reflexivity|intro x;apply founded_reads]. Qed.
Lemma intersection a b :
  J (exists d, forall x, R x d <-> R x a /\ R x b).
Proof.
  apply separate. exists (mem (Var 0) (Var 1)),(fun _ => b).
  split;[reflexivity|intro x;reflexivity].
Qed.

Lemma minimal_from_subset a b c :
  RelativeDomain.transitive B M a -> regular a -> sub c a -> R c b ->
  J (exists x, minimal x b).
Proof.
  intros trans reg small cb deny. apply (intersection a b). intros [d hd].
  assert (empty : forall x, R x d -> B).
  { intros x xd. apply (reg d (fun z hz => proj1 (proj1 (hd z) hz)) x xd).
    intros [z [zd least]]. apply deny. exists z. destruct (proj1 (hd z) zd) as [za zb].
    split; [exact zb|]. intros y yz yb. apply (least y yz),(proj2 (hd y)).
    split;[exact (trans z za y yz)|exact yb]. }
  apply deny. exists c. split;[exact cb|]. intros y yc yb. apply (empty y),(proj2 (hd y)).
  split;[apply small,yc|exact yb].
Qed.
Lemma founded_step a : (forall c, R c a -> founded c) -> founded a.
Proof.
  intro ih. split; [split|].
  - intros b edge x xb reject. apply (proj1 (hierarchy a b) edge).
    intros [c [ca bc]]. apply (proj2 (hierarchy a x));[|exact reject].
    apply RelativeR.unit. exists c. split;[exact ca|].
    exact (proj1 (proj1 (ih c ca)) x (bc x xb)).
  - intros c ca. apply hierarchy, RelativeR.unit. exists c. split;[exact ca|exact (proj2 (proj1 (ih c ca)))].
  - intros b small c cb reject. apply (proj1 (hierarchy a c) (small c cb)).
    intros [d [da cd]]. destruct (ih d da) as [[trans _] reg].
    exact (minimal_from_subset (V d) b c trans reg cd cb reject).
Qed.

Lemma least P (def : definable P) (step : forall a, (forall b, R b a -> P b) -> P a) :
  forall a, founded a -> P a.
Proof.
  intros a [[trans inc] reg]. apply (RelativeCardSets.definable_stable B M P def a).
  intro deny. apply (separate (V a) _ (RelativeCardSets.definable_not B M P def)).
  intros [d hd]. apply deny,step. intros x xa. apply (RelativeCardSets.definable_stable B M P def x).
  intro no. assert (xd : R x d) by (apply (proj2 (hd x));split;[apply inc,xa|exact no]).
  apply (reg d (fun y hy => proj1 (proj1 (hd y) hy)) x xd).
  intros [z [zd minimal_z]]. destruct (proj1 (hd z) zd) as [za nz].
  apply nz,step. intros y yz. apply (RelativeCardSets.definable_stable B M P def y).
  intro ny. apply (minimal_z y yz),(proj2 (hd y)). split;[exact (trans z za y yz)|exact ny].
Qed.

Definition below_bad a := forall b, (founded b -> B) -> R a (V b).
Lemma below_bad_def : definable below_bad.
Proof.
  exists (All (Imp (Not founded_formula) (mem (Var 1) (vh (Var 0))))),(fun _ => hs_default M).
  split;[reflexivity|]. intro x. split; intros h b nb.
  - apply (h b). intro f. apply nb,(proj1 (founded_reads _) f).
  - apply (h b). intro f. apply nb,(proj2 (founded_reads _) f).
Qed.
Lemma bad_child b : (founded b -> B) -> J (exists c, R c b /\ (founded c -> B)).
Proof.
  intros bad no. apply bad,founded_step. intros c cb.
  apply (RelativeCardSets.definable_stable B M _ founded_def).
  intro badc. apply no. exists c. auto.
Qed.
Lemma below_bad_step a : (forall x, R x a -> below_bad x) -> below_bad a.
Proof.
  intros ih b bad. apply hierarchy. intros deny. apply (bad_child b bad).
  intros [c [cb badc]]. apply deny. exists c. split;[exact cb|intros x xa;exact (ih x xa c badc)].
Qed.
Lemma founded_irreflexive a : founded a -> R a a -> B.
Proof.
  apply (least (fun x => R x x -> B)).
  - exists (Not (mem (Var 0) (Var 0))),(fun _ => hs_default M). split;[reflexivity|intro x;reflexivity].
  - intros x ih xx. exact (ih x xx xx).
Qed.
Theorem all_founded a : founded a.
Proof.
  apply (RelativeCardSets.definable_stable B M _ founded_def). intro bad.
  apply (separate (V a) _ founded_def). intros [d spec].
  assert (fd : founded d) by (apply founded_step;intros x xd;exact (proj2 (proj1 (spec x) xd))).
  apply (founded_irreflexive d fd),(proj2 (spec d)). split;[|exact fd].
  exact (least _ below_bad_def below_bad_step d fd a bad).
Qed.
Theorem formula_induction p v (wf : formula_wf TH p = true) :
  let P := fun x => reads (hs_extend M x v) p in
  (forall a, (forall b, R b a -> P b) -> P a) -> forall a, P a.
Proof.
  intros P step a. assert (def : definable P).
  { exists p,v. split;[exact wf|reflexivity]. } exact (least P def step a (all_founded a)).
Qed.
Theorem regularity a : regular a.
Proof.
  destruct (all_founded a) as [[_ inc] reg]. intros b small c cb.
  exact (reg b (fun x hx => inc x (small x hx)) c cb).
Qed.
End Classes.
Print Assumptions formula_induction.
Print Assumptions regularity.
