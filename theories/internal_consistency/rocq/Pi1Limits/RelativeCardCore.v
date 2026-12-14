(** Cardinal representatives lie in V(alpha) for a natural alpha meeting
    every standard rank margin. The existential bound is answer-relative. *)
From Hw Require Import Syntax Theories HSetoidSemantics HInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardInduction RelativeCardOrdinals.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation def := (RelativeCardSets.definable B M).
Local Abbreviation hierarchy := (RelativeCardSets.hierarchy B M hm).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation superset := (RelativeCardOrdinals.superset B M hm).
Local Abbreviation closed_sub := (RelativeCardOrdinals.v_subset B M hm).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Definition core x := J (exists alpha, N alpha /\ R x (V alpha)).
Lemma core_stable x : J (core x) -> core x.
Proof. intros again no. apply again. intro yes. exact (yes no). Qed.
Lemma monotone a b (ab:sub a b) : sub (V a) (V b).
Proof.
  intros x xa no. apply (proj1 (hierarchy a x) xa). intros [u [ua xu]].
  apply (proj2 (hierarchy b x));[|exact no]. apply RelativeR.unit.
  exists u. split;[apply ab,ua|exact xu].
Qed.
Lemma idem a : sub (V (V a)) (V a).
Proof.
  pose (p := subset (vh (vh (Var 0))) (vh (Var 0))).
  apply (RelativeCardInduction.formula_induction B M hm p (fun _=>a) eq_refl).
  intros x ih y edge no. apply (proj1 (hierarchy (V x) y) edge).
  intros [c [cx yc]]. apply (proj1 (hierarchy x c) cx). intros [z [zx cz]].
  apply (proj2 (hierarchy x y));[|exact no]. apply RelativeR.unit. exists z. split;[exact zx|].
  intros t ty. apply (ih z zx). exact (monotone c (V z) cz t (yc t ty)).
Qed.
Lemma natural_in_core a (ca:N a) : core a.
Proof.
  intro no. apply (RelativeCardOrdinals.successor_core B M hm a ca).
  intros [b [s cb]]. apply no. exists b. split;[exact cb|].
  apply superset,(RelativeCardOrdinals.self_in_successor B M hm a b s).
Qed.
Lemma subset_core x y (xy:sub x y) (cy:core y) : core x.
Proof.
  intro no. apply cy. intros [alpha [paid bound]]. apply no. exists alpha.
  split;[exact paid|exact (closed_sub x y alpha bound xy)].
Qed.
Lemma member_core x y (xy:R x y) (cy:core y) : core x.
Proof.
  intro no. apply cy. intros [alpha [paid bound]]. apply no. exists alpha.
  split;[exact paid|exact (RelativeCardOrdinals.level_trans B M hm alpha y bound x xy)].
Qed.
Lemma hierarchy_core x (cx:core x) : core (V x).
Proof.
  intro no. apply cx. intros [a [paid bound]]. apply no. exists a. split;[exact paid|].
  apply idem,(RelativeCardSets.hierarchy_edge B M hm),bound.
Qed.
Theorem comprehension a P (ca:core a) (predicate:def P) :
  J (exists b, core b /\ forall x, R x b <-> R x a /\ P x).
Proof.
  intro no. apply (RelativeCardSets.separation B M hm a P predicate). intros [b spec].
  apply no. exists b. split;[|exact spec]. apply (subset_core b a);[|exact ca].
  intros x xb. exact (proj1 (proj1 (spec x) xb)).
Qed.
Definition power a p := forall z, R z p <-> sub z a.
Theorem powerset a (ca:core a) : J (exists p, core p /\ power a p).
Proof.
  intro no. apply ca. intros [alpha [paid bound]]. apply (RelativeCardOrdinals.successor_core B M hm alpha paid).
  intros [beta [s pb]]. pose proof (RelativeCardOrdinals.self_in_successor B M hm alpha beta s) as edge.
  pose proof (RelativeCardSets.hierarchy_edge B M hm alpha beta edge) as levels.
  assert (defsub : def (fun z => sub z a)).
  { exists (subset (Var 0)(Var 1)),(fun _=>a);split;[reflexivity|intro x;reflexivity]. }
  apply (comprehension (V beta) _ (hierarchy_core beta (natural_in_core beta pb)) defsub).
  intros [p [cp spec]]. apply no. exists p. split;[exact cp|].
  intro z. rewrite spec. split;[tauto|]. intro za. split;[|exact za].
  apply (closed_sub z (V alpha) beta levels).
  intros x xz. exact (RelativeCardOrdinals.level_trans B M hm alpha a bound x (za x xz)).
Qed.
Theorem tags anchor (ca:core anchor) :
  J (exists z one, core z /\ core one /\ empty_set z /\
     (forall x, R x one <-> E x z) /\ (E z one -> B)).
Proof.
  intro no. assert (neg : def (fun x => E x x -> B)).
  { exists (Not (Eq (Var 0)(Var 0))),(fun _=>anchor). split;[reflexivity|reflexivity]. }
  apply (comprehension anchor _ ca neg). intros [z [cz empty]].
  assert (ez : empty_set z) by (intros x xz;exact (proj2 (proj1 (empty x) xz) (RelativeHLogic.refl B M hm x))).
  apply cz. intros [a [pa bound]].
  assert (at_z : def (fun x => E x z)).
  { exists (Eq (Var 0)(Var 1)),(fun _=>z). split;[reflexivity|reflexivity]. }
  apply (comprehension (V a) _ (hierarchy_core a (natural_in_core a pa)) at_z).
  intros [one [co spec]]. assert (singleton : forall x, R x one <-> E x z).
  { intro x. rewrite spec. split;[tauto|]. intro eq. split;[|exact eq].
    exact (proj2 (RelativeCardOrdinals.transfer B M hm x z (V a) eq) bound). }
  apply no. exists z,one;repeat split;try assumption.
  - apply singleton.
  - apply singleton.
  - intro eq. apply (ez z). apply (proj2 (RelativeHLogic.mem_congr B M hm z z z one
      (RelativeHLogic.refl B M hm z) eq)),singleton,RelativeHLogic.refl,hm.
Qed.
End Objects.
Print Assumptions comprehension.
Print Assumptions powerset.
Print Assumptions tags.
