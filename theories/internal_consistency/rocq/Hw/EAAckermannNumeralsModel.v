(** Exact original numeral axioms in the bounded relational H carrier. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics
  EAAckermannBits EAAckermannNumerals EAAckermannVBarLaw EAAckermannModelCarrier.
Unset Implicit Arguments.

Section NumeralSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (c w n B D : er_carrier M) (z : eah_carrier M D).
Let N := eah_structure M c w n B D z.
Context (AN : er_algebra N).
Let A := er_model_algebra M HM.

Lemma eaan_member_variables rho i j :
  er_formula_denote N rho (mem (Var i) (Var j)) <->
  eaa_member M (eah_value M D (rho i)) (eah_value M D (rho j)).
Proof. exact (er_le_values N AN rho (Var i) (Var j) (rho i) (rho j)
  (er_var_eval N AN rho i) (er_var_eval N AN rho j)). Qed.

Lemma eaan_equal_variables rho i j :
  er_formula_denote N rho (Eq (Var i) (Var j)) <->
  er_equality M (eah_value M D (rho i)) (eah_value M D (rho j)).
Proof. exact (er_eq_values N AN rho (Var i) (Var j) (rho i) (rho j)
  (er_var_eval N AN rho i) (er_var_eval N AN rho j)). Qed.

Lemma eaan_empty_denote rho : er_formula_denote N rho (empty (Var 0)) <->
  eaa_numeral M 0 (eah_value M D (rho 0)).
Proof.
  change ((forall i, ~er_formula_denote N (er_extend N i rho) (mem (Var 0) (Var 1))) <->
    forall i, ~eaa_member M i (eah_value M D (rho 0))).
  setoid_rewrite eaan_member_variables. cbn [er_extend]. split.
  - intros H i Hi. pose proof (eav_member_domain M classic HM D
      (eah_value M D (rho 0)) i (eah_value_bound M D (rho 0)) Hi) as Hdi.
    exact (H (exist _ i Hdi) Hi).
  - intros H i. apply H.
Qed.

Lemma eaan_successor_restrict (a b : eah_carrier M D) :
  (forall i : eah_carrier M D,
    eaa_member M (eah_value M D i) (eah_value M D b) <->
      er_equality M (eah_value M D i) (eah_value M D a) \/
      eaa_member M (eah_value M D i) (eah_value M D a)) <->
  eaa_set_successor M (eah_value M D a) (eah_value M D b).
Proof.
  split.
  - intros H i. split.
    + intro Hib. pose proof (eav_member_domain M classic HM D (eah_value M D b) i
        (eah_value_bound M D b) Hib) as Hdi.
      exact (proj1 (H (exist _ i Hdi)) Hib).
    + intro Hi. assert (Hdi : ~er_order M D i).
      { destruct Hi as [Ei|Hi].
        - intro HDi. apply (eah_value_bound M D a).
          exact (proj1 (er_order_proper M A D D i (eah_value M D a)
            (er_eq_refl M A D) Ei) HDi).
        - exact (eav_member_domain M classic HM D (eah_value M D a) i
            (eah_value_bound M D a) Hi). }
      exact (proj2 (H (exist _ i Hdi)) Hi).
  - intros H i. apply H.
Qed.

Lemma eaan_successor_denote rho :
  er_formula_denote N rho (successor (Var 0) (Var 1)) <->
  eaa_set_successor M (eah_value M D (rho 0)) (eah_value M D (rho 1)).
Proof.
  change ((forall i, er_formula_denote N (er_extend N i rho)
    (Iff (mem (Var 0) (Var 2)) (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1))))) <->
    eaa_set_successor M (eah_value M D (rho 0)) (eah_value M D (rho 1))).
  assert (E : forall i, er_formula_denote N (er_extend N i rho)
    (Iff (mem (Var 0) (Var 2)) (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1)))) <->
    (eaa_member M (eah_value M D i) (eah_value M D (rho 1)) <->
      er_equality M (eah_value M D i) (eah_value M D (rho 0)) \/
      eaa_member M (eah_value M D i) (eah_value M D (rho 0)))).
  { intro i. rewrite (er_iff_denote N classic), (er_or_denote N classic),
      !eaan_member_variables, eaan_equal_variables. reflexivity. }
  setoid_rewrite E. apply eaan_successor_restrict.
Qed.

Theorem eaan_numeral_denote k rho :
  er_formula_denote N rho (numeral k) <-> eaa_numeral M k (eah_value M D (rho 0)).
Proof.
  revert rho. induction k; intro rho; [apply eaan_empty_denote|].
  cbn [numeral]. rewrite (er_ex_denote N classic).
  assert (E : forall a, er_formula_denote N (er_extend N a rho)
    (And (numeral k) (successor (Var 0) (Var 1))) <->
    (eaa_numeral M k (eah_value M D a) /\
      eaa_set_successor M (eah_value M D a) (eah_value M D (rho 0)))).
  { intro a. rewrite (er_and_denote N classic), IHk, eaan_successor_denote. reflexivity. }
  setoid_rewrite E. cbn [eaa_numeral]. split.
  - intros [a [Ha Hs]]. exists (eah_value M D a). auto.
  - intros [a [Ha Hs]].
    pose proof (eaa_set_successor_member M HM a (eah_value M D (rho 0)) Hs) as Hab.
    pose proof (eav_member_domain M classic HM D (eah_value M D (rho 0)) a
      (eah_value_bound M D (rho 0)) Hab) as Hda.
    exists (exist _ a Hda). auto.
Qed.

End NumeralSemantics.

Theorem eaan_numeral_axiom M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    c w n B D (z : eah_carrier M D) k h :
  er_zero M (eah_value M D z) -> ean_field M c w (eah_value M D z) D ->
  ent_tower_trace M c w n B -> eaa_index_value M (S k) h -> er_order M h n ->
  forall rho, er_formula_denote (eah_structure M c w n B D z) rho (Ex (numeral k)).
Proof.
  intros Hz HD Htrace Hh Hhn rho.
  pose proof (eah_tower_algebra M classic HM c w n B D z Hz HD Htrace) as AN.
  destruct (eaa_numeral_below_tower M classic HM k c w n B (eah_value M D z) D h
    Hz HD Htrace Hh Hhn) as [a [Ha Hnum]].
  apply (proj2 (er_ex_denote (eah_structure M c w n B D z) classic rho (numeral k))).
  exists (exist _ a Ha). apply (proj2 (eaan_numeral_denote M classic HM c w n B D z AN k
    (er_extend (eah_structure M c w n B D z) (exist _ a Ha) rho))). exact Hnum.
Qed.

Theorem eaan_numeral_axiom_sound M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    c w n B D (z : eah_carrier M D) k h p :
  er_zero M (eah_value M D z) -> ean_field M c w (eah_value M D z) D ->
  ent_tower_trace M c w n B -> eaa_index_value M (S k) h -> er_order M h n ->
  axiom_formula THFinite (HNumeral k) = Some p ->
  forall rho, er_formula_denote (eah_structure M c w n B D z) rho p.
Proof.
  intros Hz HD Htrace Hh Hhn Hax. apply numeral_guard in Hax as [_ ->].
  exact (eaan_numeral_axiom M classic HM c w n B D z k h Hz HD Htrace Hh Hhn).
Qed.

Print Assumptions eaan_numeral_denote.
Print Assumptions eaan_numeral_axiom.
Print Assumptions eaan_numeral_axiom_sound.
