(** Primitive H set constructions with an arbitrary answer. Separation takes
    an actual H formula, including its parameter valuation. *)
From Hw Require Import Syntax Theories HSetoidSemantics.
From Pi1Limits Require RelativeR RelativeRecovery RelativeHLogic RelativeDomain.
Unset Implicit Arguments.

Section Structure.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Definition included (a b : X) := forall x, R x a -> R x b.
Definition definable (P : X -> Prop) :=
  exists p v, formula_wf TH p = true /\ forall x, reads (hs_extend M x v) p <-> P x.

Lemma renamed v f p : reads v (ren f p) <-> reads (fun i => v (f i)) p.
Proof. rewrite ren_as_subst; apply RelativeHLogic.substitution. Qed.

Lemma separation a P (def : definable P) :
  J (exists b, forall x, R x b <-> R x a /\ P x).
Proof.
  destruct def as [p [v [wf spec]]].
  assert (ax : axiom_formula TH (HSep (Var 0) (ren (up_ren S) p)) =
    Some (separation_formula (Var 0) (ren (up_ren S) p))).
  { unfold axiom_formula, raw_axiom, guard. cbn [is_h].
    unfold separation_formula. cbn [formula_wf Ex Iff And mem term_wf rel2_ok].
    now rewrite !formula_wf_ren, wf. }
  pose proof (hm _ _ ax (hs_extend M a v)) as cut.
  apply RelativeHLogic.existential in cut.
  intros reject. apply cut. intros [b hb]. apply reject. exists b. intro x.
  specialize (hb x). apply RelativeHLogic.conjunction in hb.
  assert (shift : reads (hs_extend M x (hs_extend M b (hs_extend M a v)))
      (ren (up_ren S) (ren (up_ren S) p)) <-> reads (hs_extend M x v) p).
  { rewrite !renamed. apply RelativeRecovery.interpret_ext. intros [|i]; reflexivity. }
  destruct hb as [to from]. split.
  - intro h. specialize (to h). apply RelativeHLogic.conjunction in to.
    destruct to as [mem matches]. split; [exact mem|].
    exact (proj1 (spec x) (proj1 shift matches)).
  - intros [mem matches]. apply from, RelativeHLogic.conjunction. split; [exact mem|].
    exact (proj2 shift (proj2 (spec x) matches)).
Qed.

Lemma extensional a b : E a b <-> forall x, R x a <-> R x b.
Proof.
  pose (v := fun i:nat => match i with 0 => a | _ => b end).
  pose proof (hm (HExt (Var 0) (Var 1)) _ eq_refl v) as rule.
  apply RelativeHLogic.conjunction in rule as [to from]. split.
  - intros eq x. specialize (to eq x). unfold Iff in to. apply RelativeHLogic.conjunction in to. exact to.
  - intro same. apply from. intro x. apply RelativeHLogic.conjunction, same.
Qed.

Lemma hierarchy a b : R b (V a) <-> J (exists z, R z a /\ included b (V z)).
Proof.
  pose (v := fun i:nat => match i with 0 => a | _ => b end).
  pose proof (hm (HV (Var 0) (Var 1)) _ eq_refl v) as rule.
  apply RelativeHLogic.conjunction in rule as [to from]. split.
  - intros mem reject. specialize (to mem). apply RelativeHLogic.existential in to.
    apply to. intros [z spec]. apply reject. exists z. apply RelativeHLogic.conjunction in spec. exact spec.
  - intro h. apply from, RelativeHLogic.existential. intro reject.
    apply h. intros [z spec]. apply reject. exists z. apply RelativeHLogic.conjunction. exact spec.
Qed.
Lemma hierarchy_edge x y : R x y -> R (V x) (V y).
Proof. intro edge. apply hierarchy, RelativeR.unit. exists x;split;[exact edge|intros z h;exact h]. Qed.

Lemma definable_stable P (def : definable P) x : J (P x) -> P x.
Proof.
  destruct def as [p [v [wf spec]]]. intro h. apply (proj1 (spec x)), RelativeHLogic.stable.
  intro no. apply h. intro yes. apply no,(proj2 (spec x)),yes.
Qed.
Lemma definable_not P (def : definable P) : definable (fun x => P x -> B).
Proof.
  destruct def as [p [v [wf spec]]]. exists (Not p),v. split;[exact wf|].
  intro x. change ((reads (hs_extend M x v) p -> B) <-> (P x -> B)). now rewrite spec.
Qed.
End Structure.
Print Assumptions separation.
Print Assumptions hierarchy.
