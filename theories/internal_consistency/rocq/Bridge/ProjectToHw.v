(** The converse uses the bounded Hw graph itself as an EA induction
    predicate on a supplied project segment. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SuperexponentialCut EAInterpretation
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers EANativeInduction
  EANativeModelLaws EANativeOrder EANativeDivision EANativeCodingSyntax EANativeFieldSemantics
  EANativeFields EANativeTower EANativeTowerSemantics EANativeTowerDownward EANativeCutSum
  EASumSemantics EAAckermannBits.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerRowSyntax
  ArithmeticTowerRowValues ArithmeticDoubleTowerDomain.
From PTSHw Require Import HWArithmetic HWDeduction.
From Bridge Require Import EncodedGuard.
Import ListNotations.
Module ND := ElementaryArithmetic.ElementaryArithmetic.
Module Logic := ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Lemma project_initial h cap w t x : ND.derives []
  (P.Imp (TS.segment h cap w t) (P.Imp (BD.digitF t w P.Zero x) (P.Eq x TS.two))).
Proof. apply ND.imp_intro,ND.imp_intro. eapply ArithmeticTowerRowValues.initial;
  [apply Logic.under,Logic.here|apply Logic.here]. Qed.
Lemma project_edge h cap w t i x y : ND.derives []
  (P.Imp (TS.segment h cap w t) (P.Imp (P.Le (P.Succ i) h)
    (P.Imp (BD.digitF t w (P.Succ i) y) (P.Imp (BD.digitF t w i x) (P.Eq y (P.Exp x)))))).
Proof. do 4 apply ND.imp_intro. eapply ArithmeticTowerRowValues.successor;
  [do 3 apply Logic.under|do 2 apply Logic.under|apply Logic.under|]; apply Logic.here. Qed.

Section Model.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Notation "a ≼ b" := (er_order M a b) (at level 70).
Local Abbreviation den rho f := (er_formula_denote M rho (encode f)).
Local Abbreviation val rho t x := (er_term_denote M rho (encode_term t) x).

Lemma shifted_segment rho a h c w t : den rho (TS.segment h c w t) ->
  den (er_extend M a rho) (TS.segment (P.shift_term h) (P.shift_term c)
    (P.shift_term w) (P.shift_term t)).
Proof.
  unfold P.shift_term. rewrite <- (ArithmeticTowerRowSyntax.segment_rename h c w t S).
  rewrite formula_rename, (er_formula_denote_ren M A). exact (fun H => H).
Qed.

Definition two_later i x := forall j k, er_successor M i j -> er_successor M j k ->
  ent_bounded_tower M k x.
Definition induction_formula := Imp (le (Var 0) (Var 1))
  (bounded_forall (Var 2) (Imp (field_formula (Var 3) (Var 4) (Var 1) (Var 0))
    (bounded_tower_formula (succ (succ (Var 1))) (Var 0)))).
Definition row h t w i := i ≼ h -> forall x, x ≼ t -> ean_field M t w i x -> two_later i x.
Lemma row_definable h t w : ean_bounded_definable M (row h t w).
Proof.
  exists induction_formula, (enc_values M [h;t;w]). split; [reflexivity|]. intro i.
  set (rho := er_extend M i (enc_values M [h;t;w])).
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (bounded_forall (Var 2) (Imp (field_formula (Var 3) (Var 4) (Var 1) (Var 0))
      (bounded_tower_formula (succ (succ (Var 1))) (Var 0))))) <-> row h t w i).
  rewrite (ean_le_variables M A rho), (enc_bounded_forall_denote M A rho _ _ t (er_var_eval M A rho 2)).
  unfold row. split; intros H L x B F.
  - specialize (H L x B). set (tau := er_extend M x rho).
    specialize (H (proj2 (ean_field_denote M classic A tau _ _ _ _ t w i x
      (er_var_eval M A tau 3) (er_var_eval M A tau 4) (er_var_eval M A tau 1) (er_var_eval M A tau 0)) F)).
    intros j k ij jk. apply (proj1 (ent_bounded_tower_denote M classic HM tau _ _ k x
      (er_fn1_eval M tau 0 _ j k (er_fn1_eval M tau 0 _ i j (er_var_eval M A tau 1) ij) jk)
      (er_var_eval M A tau 0))); exact H.
  - set (tau := er_extend M x rho).
    apply (proj1 (ean_field_denote M classic A tau _ _ _ _ t w i x
      (er_var_eval M A tau 3) (er_var_eval M A tau 4) (er_var_eval M A tau 1) (er_var_eval M A tau 0))) in F.
    destruct (er_unary_total M A 0 i) as [j ij], (er_unary_total M A 0 j) as [k jk].
    apply (proj2 (ent_bounded_tower_denote M classic HM tau _ _ k x
      (er_fn1_eval M tau 0 _ j k (er_fn1_eval M tau 0 _ i j (er_var_eval M A tau 1) ij) jk)
      (er_var_eval M A tau 0))). exact (H L x B F j k ij jk).
Qed.

Lemma segment_to_hw rho ph pc pw pt h w t :
  val rho ph h -> val rho pw w -> val rho pt t ->
  den rho (TS.segment ph pc pw pt) -> ent_superexp M h.
Proof.
  intros hh hw ht segment.
  assert (all_rows : forall i, row h t w i).
  { apply (ean_definable_induction M classic HM); [apply row_definable| |].
    - intros z hz _ x _ field o two zo ot. set (tau := er_extend M x rho).
      pose proof (er_provable_sound M classic HM _ (closed_proof _ (project_initial
        (P.shift_term ph) (P.shift_term pc) (P.shift_term pw) (P.shift_term pt) (P.Var 0))) tau) as law.
      specialize (law (shifted_segment _ x _ _ _ _ segment)
        (digit_from_field M classic HM tau _ _ P.Zero (P.Var 0) t w z x
          (lift M _ x _ _ ht) (lift M _ x _ _ hw) hz (er_var_eval M A tau 0) field)).
      pose proof (er_fn1_eval M tau 0 _ o two (er_fn1_eval M tau 0 zero z o hz zo) ot) as two_val.
      pose proof (proj1 (er_eq_values M A tau _ _ x two (er_var_eval M A tau 0) two_val) law) as eq.
      apply (ent_bounded_tower_successor M classic HM o two o x ot).
      + apply (proj2 (er_unary_proper M A 1 o o x two (er_eq_refl M A o) eq)).
        apply (eaa_exp_one_value M HM); [exists z; auto|exact ot].
      + apply (ent_bounded_tower_successor M classic HM z o z o zo);
          [apply (proj2 (er_exp_zero_iff M A (ean_model_base_laws M classic HM) z o hz)); exact zo|
           exact (ent_bounded_tower_zero M classic HM z hz)].
    - intros i si is IH le y _ fy j k sj jk.
      destruct (ean_field_total M classic HM t w i) as [x [xb fx]].
      pose proof (IH (ean_order_transitive M classic HM _ _ _ (ean_successor_le M classic HM _ _ is) le)
        x xb fx si j is sj) as prev.
      apply (ent_bounded_tower_successor M classic HM j k x y jk); [|exact prev].
      set (tau := er_extend M y (er_extend M x (er_extend M i rho))).
      pose (lifted := fun t => P.shift_term (P.shift_term (P.shift_term t))).
      pose proof (er_provable_sound M classic HM _ (closed_proof _ (project_edge
        (lifted ph) (lifted pc) (lifted pw) (lifted pt) (P.Var 2) (P.Var 1) (P.Var 0))) tau) as law.
      pose proof (shifted_segment _ y _ _ _ _ (shifted_segment _ x _ _ _ _ (shifted_segment _ i _ _ _ _ segment))) as sg.
      pose proof (lift M _ y _ _ (lift M _ x _ _ (lift M _ i _ _ ht))) as tt.
      pose proof (lift M _ y _ _ (lift M _ x _ _ (lift M _ i _ _ hw))) as ww.
      pose proof (lift M _ y _ _ (lift M _ x _ _ (lift M _ i _ _ hh))) as he.
      pose proof (er_fn1_eval M tau 0 _ i si (er_var_eval M A tau 2) is) as vnext.
      specialize (law sg (proj2 (er_le_values M A tau _ _ si h vnext he) le)
        (digit_from_field M classic HM tau _ _ (P.Succ (P.Var 2)) (P.Var 0) _ _ _ _ tt ww
          vnext (er_var_eval M A tau 0) fy)
        (digit_from_field M classic HM tau _ _ (P.Var 2) (P.Var 1) _ _ _ _ tt ww
          (er_var_eval M A tau 2) (er_var_eval M A tau 1) fx)).
      apply (proj1 (erv_unary_variable M A tau 1 1 y)).
      exact (proj1 (er_equal_term_evaluations M A tau (Var 0) (exp2 (Var 1)) law y)
        (er_var_eval M A tau 0)). }
  destruct (ean_field_total M classic HM t w h) as [x [xb fx]].
  destruct (er_unary_total M A 0 h) as [j hj], (er_unary_total M A 0 j) as [k jk].
  apply (ent_superexp_downward M classic HM h k); [exists x; exact (all_rows h
    (ean_order_reflexive M classic HM h) x xb fx j k hj jk)|].
  eapply (ean_order_transitive M classic HM); apply (ean_successor_le M classic HM); eassumption.
Qed.

Theorem D_to_doubleS rho : den rho ArithmeticDoubleTowerDomain.domain ->
  er_formula_denote M rho double_superexp_cut_template.
Proof.
  intro D. apply (proj1 (er_ex_denote M classic _ _)) in D as [h dh].
  apply (proj1 (er_and_denote M classic _ _ _)) in dh as [half tower].
  apply (proj2 (er_ex_denote M classic _ _)). exists h.
  apply (proj2 (er_and_denote M classic _ _ _)). split; [exact half|].
  apply (proj1 (er_ex_denote M classic _ _)) in tower as [b tower].
  apply (proj1 (er_ex_denote M classic _ _)) in tower as [cap tower].
  apply (proj1 (er_ex_denote M classic _ _)) in tower as [w tower].
  apply (proj1 (er_ex_denote M classic _ _)) in tower as [t tower].
  apply (proj1 (er_and_denote M classic _ _ _)) in tower as [seg _].
  apply (proj2 (ent_superexp_denote M classic HM (er_extend M h rho) (Var 0) h (er_var_eval M A _ 0))).
  exact (segment_to_hw _ (P.Var 4) (P.Var 2) (P.Var 1) (P.Var 0) h w t
    (er_var_eval M A _ 4) (er_var_eval M A _ 1) (er_var_eval M A _ 0) seg).
Qed.
Theorem guard_equivalence rho :
  er_formula_denote M rho double_superexp_cut_template <-> den rho ArithmeticDoubleTowerDomain.domain.
Proof. split; [apply (doubleS_to_D M classic HM)|apply D_to_doubleS]. Qed.
End Model.
Print Assumptions guard_equivalence.
