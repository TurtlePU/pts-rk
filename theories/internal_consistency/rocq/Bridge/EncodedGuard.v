(** Realization of the literal project tower syntax on the recoded Hw table. *)
From Hw Require Import Syntax Theories TraceFormulas EAInterpretation EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers EANativeOrder
  EANativeModelLaws EANativePredecessor EANativeCodingAlgebra EANativeCodingSyntax
  EANativeQuotient EANativeDivision EANativeFieldSemantics EANativeFields EASumSemantics.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticBoundedDigits
  ArithmeticTableDigits ArithmeticTowerSyntax ArithmeticHalvingDeductions ArithmeticDoubleTowerDomain.
From PTSHw Require Import HWArithmetic.
From Bridge Require Import GuardRecode.

Module P := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module TS := ArithmeticTowerSyntax.ArithmeticTowerSyntax.
Module BD := ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Module TD := ArithmeticTableDigits.ArithmeticTableDigits.

Section Model.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Notation "a ≼ b" := (er_order M a b) (at level 70).
Local Abbreviation val rho t x := (er_term_denote M rho (encode_term t) x).
Local Abbreviation den rho f := (er_formula_denote M rho (encode f)).

Lemma lift rho a t x : val rho t x -> val (er_extend M a rho) (P.shift_term t) x.
Proof. unfold P.shift_term. rewrite term_rename. apply (proj2 (enc_term_lift M rho _ a x)). Qed.
Lemma lift3 rho a b c t x : val rho t x ->
  val (er_extend M c (er_extend M b (er_extend M a rho))) (TD.up3 t) x.
Proof.
  unfold TD.up3. rewrite term_rename, er_term_denote_ren. exact (fun H => H).
Qed.
Lemma bounded_ex rho t B b : val rho t b ->
  (den rho (P.BEx t B) <-> exists a, a ≼ b /\ den (er_extend M a rho) B).
Proof.
  intro ht. cbn [P.BEx encode]. rewrite (er_ex_denote M classic).
  split; intros [x H]; exists x.
  - apply (er_and_denote M classic) in H as [L D]. split; [|exact D].
    exact (proj1 (er_le_values M A _ _ _ x b (er_var_eval M A _ 0) (lift _ x _ _ ht)) L).
  - apply (proj2 (er_and_denote M classic _ _ _)). split; [|exact (proj2 H)].
    exact (proj2 (er_le_values M A _ _ _ x b (er_var_eval M A _ 0) (lift _ x _ _ ht)) (proj1 H)).
Qed.
Lemma bounded_all rho t B b : val rho t b ->
  (den rho (P.BAll t B) <-> forall a, a ≼ b -> den (er_extend M a rho) B).
Proof.
  intro ht. change ((forall a, er_formula_denote M (er_extend M a rho)
    (le (Var 0) (encode_term (P.shift_term t))) -> den (er_extend M a rho) B) <->
    forall a, a ≼ b -> den (er_extend M a rho) B).
  split; intros H a L; apply (H a).
  - exact (proj2 (er_le_values M A _ _ _ a b (er_var_eval M A _ 0) (lift _ a _ _ ht)) L).
  - exact (proj1 (er_le_values M A _ _ _ a b (er_var_eval M A _ 0) (lift _ a _ _ ht)) L).
Qed.
Lemma strict_succ x sx y : er_successor M x sx -> ~ y ≼ x -> sx ≼ y.
Proof.
  intros H N. destruct (ean_order_total M classic HM x y) as [le|bad]; [|contradiction].
  destruct (ean_order_discrete M classic HM x y sx H le) as [eq|ok]; [|exact ok].
  exfalso. apply N. exact (proj1 (er_order_proper M A x y x x eq (er_eq_refl M A x))
    (ean_order_reflexive M classic HM x)).
Qed.

Lemma digit_from_field rho tt tw ti tx t w i x :
  val rho tt t -> val rho tw w -> val rho ti i -> val rho tx x ->
  ean_field M t w i x -> den rho (BD.digitF tt tw ti tx).
Proof.
  intros ht hw hi hx (n & q & wn & qt & shift & low).
  destruct (ean_low_total M classic HM t n) as [r [rt rem]].
  destruct (ean_shift_decomposition M classic HM t n q r shift rem)
    as (d & prod & nd & dq & sum).
  destruct rem as [d' [nd' [small _]]].
  assert (dr : ~ d ≼ r).
  { intro L. apply small. exact (proj1 (er_order_proper M A d d' r r
      (er_unary_unique M A 1 n _ _ nd nd') (er_eq_refl M A r)) L). }
  destruct low as (base & wb & smallx & k & mult & kq & kb & addx).
  pose proof (enf_mul_comm M classic HM k base mult kb) as bk.
  destruct (er_unary_total M A 0 r) as [sr rs], (er_unary_total M A 0 x) as [sx xs].
  unfold BD.digitF. apply (proj2 (bounded_ex _ _ _ _ ht)). exists q; split; [exact qt|].
  apply (proj2 (bounded_ex _ _ _ _ (lift _ q _ _ ht))). exists r; split; [exact rt|].
  apply (proj2 (bounded_ex _ _ _ _ (lift _ r _ _ (lift _ q _ _ ht)))). exists k; split.
  - exact (ean_order_transitive M classic HM _ _ _ kq qt).
  - pose (tau := er_extend M k (er_extend M r (er_extend M q rho))).
    pose proof (lift3 rho q r k tw w hw) as vw.
    pose proof (lift3 rho q r k ti i hi) as vi.
    pose proof (er_fn2_eval M tau 1 _ _ w i n vw vi wn) as vn.
    pose proof (er_fn1_eval M tau 1 _ n d vn nd) as vd.
    pose proof (er_fn2_eval M tau 1 _ _ d q prod vd (er_var_eval M A tau 2) dq) as vp.
    pose proof (er_fn1_eval M tau 1 _ w base vw wb) as vb.
    pose proof (er_fn2_eval M tau 1 _ _ base k mult vb (er_var_eval M A tau 0) bk) as vm.
    pose proof (lift3 rho q r k tx x hx) as vx.
    unfold BD.body. apply (proj2 (er_and_denote M classic _ _ _)). split.
    + exact (er_eq_same_value M A tau _ _ t (lift3 rho q r k tt t ht)
        (er_fn2_eval M tau 0 _ _ prod r t vp (er_var_eval M A tau 1) sum)).
    + apply (proj2 (er_and_denote M classic _ _ _)). split.
      * exact (proj2 (er_le_values M A tau _ _ sr d
          (er_fn1_eval M tau 0 _ r sr (er_var_eval M A tau 1) rs) vd) (strict_succ _ _ _ rs dr)).
      * apply (proj2 (er_and_denote M classic _ _ _)). split.
        -- exact (er_eq_same_value M A tau _ _ q (er_var_eval M A tau 2)
             (er_fn2_eval M tau 0 _ _ mult x q vm vx addx)).
        -- exact (proj2 (er_le_values M A tau _ _ sx base
             (er_fn1_eval M tau 0 _ x sx vx xs) vb) (strict_succ _ _ _ xs smallx)).
Qed.

Lemma source_node rho tt tw tc ti t w cap i h :
  val rho tt t -> val rho tw w -> val rho tc cap -> val rho ti i ->
  forward_table M h cap w t -> i ≼ h -> den rho (TS.node tt tw tc ti).
Proof.
  intros ht hw hc hi (_ & _ & _ & exists_digit & start & next) ih.
  destruct (exists_digit _ ih) as (x & xc & fx).
  unfold TS.node. apply (proj2 (bounded_ex _ _ _ cap hc)). exists x. split; [exact xc|].
  apply (proj2 (er_and_denote M classic _ _ _)). split.
  - eapply digit_from_field; [apply lift; exact ht|apply lift; exact hw|apply lift; exact hi|apply er_var_eval, A|exact fx].
  - apply (proj2 (er_or_denote M classic _ _ _)).
    destruct (ean_predecessor_cases M classic HM i) as [iz|[j [ji js]]].
    + left. apply (proj2 (er_and_denote M classic _ _ _)). split.
      * exact (er_eq_same_value M A _ _ zero i (lift _ x _ _ hi) iz).
      * destruct (er_unary_total M A 0 i) as [o io], (er_unary_total M A 0 o) as [two ot].
        apply (proj2 (er_eq_values M A _ _ _ x two (er_var_eval M A _ 0)
          (er_fn1_eval M _ 0 _ o two (er_fn1_eval M _ 0 zero i o iz io) ot))).
        exact (ean_field_unique M classic HM _ _ _ _ _ fx (start i o two iz io ot)).
    + right. apply (proj2 (bounded_ex _ _ _ i (lift _ x _ _ hi))). exists j. split; [exact ji|].
      apply (proj2 (er_and_denote M classic _ _ _)). split.
      * apply (er_eq_same_value M A _ _ _ i); [exact (lift _ j _ _ (lift _ x _ _ hi))|].
        exact (er_fn1_eval M _ 0 _ j i (er_var_eval M A _ 0) js).
      * destruct (exists_digit j (ean_order_transitive M classic HM j i h ji ih)) as [y [yc fy]].
        apply (proj2 (bounded_ex _ _ _ cap (lift _ j _ _ (lift _ x _ _ hc)))).
        exists y. split; [exact yc|]. apply (proj2 (er_and_denote M classic _ _ _)). split.
        -- eapply digit_from_field; [apply lift3; exact ht|apply lift3; exact hw|
             apply er_var_eval, A|apply er_var_eval, A|exact fy].
        -- apply (er_eq_same_value M A _ _ _ x); [apply er_var_eval, A|].
           exact (er_fn1_eval M _ 1 _ y x (er_var_eval M A _ 0) (next _ _ _ _ js ih fy fx)).
Qed.

Lemma source_segment rho th tc tw tt h cap w t :
  val rho th h -> val rho tc cap -> val rho tw w -> val rho tt t ->
  forward_table M h cap w t -> den rho (TS.segment th tc tw tt).
Proof.
  intros hh hc hw ht table. destruct table as [le [width [size rest]]] eqn:Et.
  unfold TS.segment. apply (proj2 (er_and_denote M classic _ _ _)). split.
  - exact (proj2 (er_le_values M A _ _ _ _ _ hh hc) le).
  - apply (proj2 (er_and_denote M classic _ _ _)). split.
    + exact (proj2 (er_le_values M A _ _ _ w w hw (er_fn1_eval M _ 0 _ cap w hc width))
        (ean_order_reflexive M classic HM w)).
    + apply (proj2 (er_and_denote M classic _ _ _)). split.
      * destruct (er_unary_total M A 0 h) as [sh hs],
          (er_binary_total M A 1 w sh) as [k wk],
          (er_binary_total M A 1 w w) as [k' wk'],
          (er_unary_total M A 1 k) as [e ke], (er_unary_total M A 1 k') as [e' ke'].
        apply (proj2 (er_le_values M A _ _ _ t e' ht
          (er_fn1_eval M _ 1 _ k' e' (er_fn2_eval M _ 1 _ _ w w k'
            (er_fn1_eval M _ 0 _ cap w hc width) (er_fn1_eval M _ 0 _ cap w hc width) wk') ke'))).
        eapply (ean_order_transitive M classic HM); [exact (ean_sequence_bound_weak M classic HM _ _ _ _ _ (size sh hs) wk ke)|].
        apply (ean_exponent_monotone M classic HM _ _ _ _ ke ke').
        apply (ean_mul_monotone_right M classic HM sh w w _ _ (enf_mul_comm M classic HM _ _ _ wk) wk').
        exact (proj1 (ean_successor_order M classic HM _ _ _ _ hs width) le).
      * apply (proj2 (bounded_all _ _ _ h hh)). intros i ih.
        eapply source_node; [apply lift; exact ht|apply lift; exact hw|apply lift; exact hc|
          apply er_var_eval, A|exact table|exact ih].
Qed.

Theorem doubleS_to_D rho :
  er_formula_denote M rho double_superexp_cut_template ->
  den rho ArithmeticDoubleTowerDomain.domain.
Proof.
  intro input. pose proof (proj1 (eas_domain_denote M A double_superexp_cut_template rho
    (double_superexp_cut_scoped 1 (Var 0) eq_refl)) input) as cut.
  destruct (doubleS_forward_table M classic HM (rho 0) cut) as (h & cap & w & t & half & table).
  destruct (proj1 (proj2 (proj2 (proj2 table))) h (ean_order_reflexive M classic HM h)) as (x & xc & fx).
  apply (proj2 (er_ex_denote M classic _ _)). exists h.
  apply (proj2 (er_and_denote M classic _ _ _)). split.
  - apply (proj2 (ean_half_variables M classic A _ 1 0)); exact half.
  - apply (proj2 (er_ex_denote M classic _ _)). exists x.
    apply (proj2 (er_ex_denote M classic _ _)). exists cap.
    apply (proj2 (er_ex_denote M classic _ _)). exists w.
    apply (proj2 (er_ex_denote M classic _ _)). exists t.
    apply (proj2 (er_and_denote M classic _ _ _)). split.
    + apply (source_segment _ (P.Var 4) (P.Var 2) (P.Var 1) (P.Var 0) h cap w t);
        try apply er_var_eval, A; exact table.
    + eapply (digit_from_field _ (P.Var 0) (P.Var 1) (P.Var 4) (P.Var 3) t w h x);
        try apply er_var_eval, A; exact fx.
Qed.
End Model.
Print Assumptions digit_from_field.
Print Assumptions doubleS_to_D.
