(** Native arithmetic for the exact coded S and 2S domains.  The only
    remaining coding boundary is downward closure of the actual S formula;
    the adjacent-halves and cut-sum arguments use the original EA model
    axioms and bounded induction directly. *)
From Hw Require Import Syntax Hilbert Theories TraceFormulas
  SuperexponentialCut EAInterpretation EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeModelLaws EANativeDivision EASumBasicLaws EASumAdditionLaws
  EASumSemantics SumArithmeticLaws SumAtomicArithmetic
  SumMultiplicationBounds SumRelationalTransfer.
Unset Implicit Arguments.

Theorem eanc_double_cut_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) n :
  eas_domain M double_superexp_cut_template n <->
  exists q, ean_half_relation M n q /\ eas_domain M superexp_cut_template q.
Proof.
  change (er_formula_denote M (fun _ => n)
    (Ex (And (half_graph_formula (Var 1) (Var 0))
      (superexp_cut_formula (Var 0)))) <->
    exists q, ean_half_relation M n q /\ eas_domain M superexp_cut_template q).
  rewrite (er_ex_denote M classic).
  assert (Hq : forall q,
    er_formula_denote M (er_extend M q (fun _ => n))
      (And (half_graph_formula (Var 1) (Var 0)) (superexp_cut_formula (Var 0))) <->
    ean_half_relation M n q /\ eas_domain M superexp_cut_template q).
  { intro q. rewrite (er_and_denote M classic), (ean_half_variables M classic A),
      (eas_superexp_value M A _ (Var 0) q (er_var_eval M A _ 0)). reflexivity. }
  split; intros [q H]; exists q; [apply (proj1 (Hq q))|apply (proj2 (Hq q))]; exact H.
Qed.

Theorem eanc_adjacent_half M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) n q r : er_addition M q r n ->
  (er_equality M q r \/ er_successor M q r) -> ean_half_relation M n q.
Proof.
  intros Hsum [E|Hsucc]. pose (A := er_model_algebra M HM).
  - left. exact (proj2 (er_binary_proper M A 0 q q q r n n
      (er_eq_refl M A q) E (er_eq_refl M A n)) Hsum).
  - pose (A := er_model_algebra M HM).
    destruct (er_binary_total M A 0 q q) as [s Hs]. right. exists s. split; [exact Hs|].
    exact (proj1 (er_add_successor_iff M A (ean_model_base_laws M classic HM)
      q q r s n Hsucc Hs) Hsum).
Qed.

(** The smaller half of any sum is below one of its two summands.  This
    statement has no coding premise and is valid in every original EA
    model, including nonstandard models. *)
Theorem eanc_sum_half_bound M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b n : er_addition M a b n ->
  exists q, ean_half_relation M n q /\ (er_order M q a \/ er_order M q b).
Proof.
  intro Hsum. pose (base := ean_model_base_laws M classic HM).
  pose (B := ea_sum_basic_laws M classic HM base).
  pose (A := ea_sum_add_laws_from_interval M classic HM base
    (ean_add_interval M classic HM)).
  destruct (ean_halving M classic HM n) as [q [r [Hqr Hadj]]].
  exists q. split.
  - exact (eanc_adjacent_half M classic HM n q r Hqr Hadj).
  - exact (sum_smaller_part_bound M B A q r a b n Hqr
      (sum_adjacent_le M B q r Hadj) Hsum).
Qed.

Theorem eanc_double_cut_contains_pairs_from_downward M
    (classic : forall P : Prop, ~~P -> P) (HM : er_model M) :
  sum_downward M (eas_domain M superexp_cut_template) ->
  sum_rel_contains_pairs M (eas_domain M double_superexp_cut_template)
    (eas_domain M superexp_cut_template).
Proof.
  intros HD a b n Ha Hb Hsum.
  destruct (eanc_sum_half_bound M classic HM a b n Hsum) as [q [Hhalf [Hqa|Hqb]]];
    apply (proj2 (eanc_double_cut_denote M classic (er_model_algebra M HM) n));
    exists q; split; try exact Hhalf.
  - exact (HD q a Ha Hqa).
  - exact (HD q b Hb Hqb).
Qed.

(** The exact formula-validity boundary. This does not assume downward
    closure of an unspecified semantic cut. *)
Theorem eanc_superexp_downward_from_validity M
    (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    (Hdown : forall rho, er_formula_denote M rho
      (Imp (superexp_cut_formula (Var 0))
        (Imp (le (Var 1) (Var 0)) (superexp_cut_formula (Var 1))))) :
  sum_downward M (eas_domain M superexp_cut_template).
Proof.
  intros a b Hb Hab. pose (A := er_model_algebra M HM).
  pose (rho := erv_values M b a a a).
  pose proof (Hdown rho) as H.
  change (er_formula_denote M rho (superexp_cut_formula (Var 0)) ->
    er_formula_denote M rho (le (Var 1) (Var 0)) ->
    er_formula_denote M rho (superexp_cut_formula (Var 1))) in H.
  rewrite (eas_superexp_value M A rho (Var 0) b (er_var_eval M A rho 0)),
    (eas_superexp_value M A rho (Var 1) a (er_var_eval M A rho 1)),
    (er_le_values M A rho (Var 1) (Var 0) a b
      (er_var_eval M A rho 1) (er_var_eval M A rho 0)) in H.
  exact (H Hb Hab).
Qed.

(** Compatibility adapter for an original-EA derivation. The active
    native route can supply the validity statement directly. *)
Theorem eanc_superexp_downward_from_proof M
    (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    (Hdown : Provable TEA
      (Imp (superexp_cut_formula (Var 0))
        (Imp (le (Var 1) (Var 0)) (superexp_cut_formula (Var 1))))) :
  sum_downward M (eas_domain M superexp_cut_template).
Proof.
  apply (eanc_superexp_downward_from_validity M classic HM).
  exact (er_provable_sound M classic HM _ Hdown).
Qed.

Theorem eanc_double_cut_contains_pairs_from_proof M
    (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    (Hdown : Provable TEA
      (Imp (superexp_cut_formula (Var 0))
        (Imp (le (Var 1) (Var 0)) (superexp_cut_formula (Var 1))))) :
  sum_rel_contains_pairs M (eas_domain M double_superexp_cut_template)
    (eas_domain M superexp_cut_template).
Proof.
  apply (eanc_double_cut_contains_pairs_from_downward M classic HM).
  exact (eanc_superexp_downward_from_proof M classic HM Hdown).
Qed.

Print Assumptions eanc_double_cut_denote.
Print Assumptions eanc_adjacent_half.
Print Assumptions eanc_sum_half_bound.
Print Assumptions eanc_double_cut_contains_pairs_from_downward.
Print Assumptions eanc_superexp_downward_from_validity.
Print Assumptions eanc_superexp_downward_from_proof.
Print Assumptions eanc_double_cut_contains_pairs_from_proof.
