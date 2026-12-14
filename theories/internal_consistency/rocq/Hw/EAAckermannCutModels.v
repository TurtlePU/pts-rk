(** A finite list of arbitrary elements of the actual S cut fits in one
    bounded H model with any fixed external rank margin. Only finite witness
    selection is used; no choice principle or arithmetic closure of 2S enters. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories SuperexponentialCut HInterpretation
  EARelationalSemantics EARelationalModelLaws EASumSemantics
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EANativeTower
  EAAckermannNumerals EAAckermannModelCarrier EAAckermannModel
  EAAckermannOrdinalTrace EAAckermannOrdinalModel.
Unset Implicit Arguments.

Section CutModels.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Cut := eas_domain M superexp_cut_template.

Lemma eacm_cut_native x : Cut x <-> ent_superexp M x.
Proof.
  exact (ent_superexp_denote M classic HM (fun _ => x) (Var 0) x
    (er_var_eval M A (fun _ => x) 0)).
Qed.

Theorem eacm_cut_zero z : er_zero M z -> Cut z.
Proof.
  intro Hz. apply (proj2 (eacm_cut_native z)). exists z.
  exact (ent_bounded_tower_zero M classic HM z Hz).
Qed.

Theorem eacm_cut_successor x sx : er_successor M x sx -> Cut x -> Cut sx.
Proof.
  intros Hsx Hx. apply (proj1 (eacm_cut_native x)) in Hx as [v Hv].
  destruct (er_unary_total M A 1 v) as [ev Hev].
  apply (proj2 (eacm_cut_native sx)). exists ev.
  exact (ent_bounded_tower_successor M classic HM x sx v ev Hsx Hev Hv).
Qed.

Theorem eacm_span_exists m x : exists y, eaa_index_span M m x y.
Proof.
  revert x. induction m as [|m IH]; intro x.
  - exists x. apply er_eq_refl, A.
  - destruct (er_unary_total M A 0 x) as [sx Hsx], (IH sx) as [y Hy].
    exists y,sx. auto.
Qed.

Theorem eacm_span_cut m x y : eaa_index_span M m x y -> Cut x -> Cut y.
Proof.
  revert x y. induction m as [|m IH]; intros x y Hspan Hx.
  - apply (proj1 (eas_one_slot M A superexp_cut_template (fun _ => x) (fun _ => y)
      (superexp_cut_formula_scoped 1 (Var 0) eq_refl) Hspan)), Hx.
  - destruct Hspan as [sx [Hsx Hspan]]. apply (IH sx y Hspan).
    exact (eacm_cut_successor x sx Hsx Hx).
Qed.

Theorem eacm_span_monotone m x y a b :
  eaa_index_span M m x a -> eaa_index_span M m y b -> er_order M x y -> er_order M a b.
Proof.
  revert x y a b. induction m as [|m IH]; intros x y a b Hxa Hyb Hxy.
  - exact (proj1 (er_order_proper M A x a y b Hxa Hyb) Hxy).
  - destruct Hxa as [sx [Hsx Hxa]], Hyb as [sy [Hsy Hyb]].
    exact (IH sx sy a b Hxa Hyb
      (proj1 (ean_successor_order M classic HM x y sx sy Hsx Hsy) Hxy)).
Qed.

Theorem eacm_finite_cut_bound count rho :
  (forall i, i < count -> Cut (rho i)) ->
  exists k, Cut k /\ forall i, i < count -> er_order M (rho i) k.
Proof.
  induction count as [|count IH]; intro Hvals.
  - destruct (er_zero_total M A) as [z Hz]. exists z. split.
    + exact (eacm_cut_zero z Hz).
    + intros i Hi. lia.
  - destruct (IH ltac:(intros i Hi; apply Hvals; lia)) as [k [Hk Hbound]].
    destruct (ean_order_total M classic HM k (rho count)) as [Hle|Hle].
    + exists (rho count). split; [apply Hvals; lia|].
      intros i Hi. destruct (Nat.eq_dec i count) as [->|Hne].
      * apply ean_order_reflexive; assumption.
      * exact (ean_order_transitive M classic HM (rho i) k (rho count) (Hbound i ltac:(lia)) Hle).
    + exists k. split; [exact Hk|]. intros i Hi.
      destruct (Nat.eq_dec i count) as [->|Hne]; [exact Hle|apply Hbound; lia].
Qed.

Theorem eacm_margin_tower margin k : Cut k ->
  exists n D c (z : eah_carrier M D),
    er_zero M (eah_value M D z) /\
    ean_field M c D (eah_value M D z) D /\ ent_tower_trace M c D n D /\
    forall i, er_order M i k -> exists a : eah_carrier M D,
      eao_ordinal M i (eah_value M D a) /\
      er_formula_denote (eah_structure M c D n D D z) (fun _ => a)
        (h_nat_minus_template margin).
Proof.
  intro Hk. destruct (eacm_span_exists margin k) as [l Hkl].
  destruct (er_unary_total M A 0 l) as [n Hln].
  pose proof (eacm_cut_successor l n Hln (eacm_span_cut margin k l Hkl Hk)) as Hn.
  apply (proj1 (eacm_cut_native n)) in Hn as [D [c [Htrace [z0 [Hz Hhead]]]]].
  assert (Hnz : ~er_zero M n).
  { intro Hzero. exact (ean_successor_strict M classic HM l n Hln
      (ean_zero_le M classic HM n l Hzero)). }
  pose proof (eaa_zero_below_tower M classic HM c D n D z0 D Hz Hhead Htrace Hnz) as HzD.
  pose (z := exist _ z0 HzD : eah_carrier M D).
  exists n,D,c,z. split; [exact Hz|]. split; [exact Hhead|]. split; [exact Htrace|].
  intros i Hik. destruct (eacm_span_exists margin i) as [j Hij].
  apply (eao_tower_margin_exists M classic HM c D n D D z Hz Hhead Htrace margin i j Hij).
  intro Hnj. apply (ean_successor_strict M classic HM l n Hln).
  exact (ean_order_transitive M classic HM n j l Hnj
    (eacm_span_monotone margin i k j l Hij Hkl Hik)).
Qed.

End CutModels.

Lemma eacm_finite_selection (X : Type) (default : X) (Q : nat -> X -> Prop) count :
  (forall i, i < count -> exists x, Q i x) ->
  exists rho : nat -> X, forall i, i < count -> Q i (rho i).
Proof.
  induction count as [|count IH]; intro H.
  - exists (fun _ => default). intros i Hi. lia.
  - destruct (IH ltac:(intros i Hi; apply H; lia)) as [rho Hrho].
    destruct (H count ltac:(lia)) as [x Hx].
    exists (fun i => if Nat.eq_dec i count then x else rho i).
    intros i Hi. destruct (Nat.eq_dec i count) as [->|Hne]; [exact Hx|apply Hrho; lia].
Qed.

Theorem eacm_parameter_model M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    margin count rho :
  (forall i, i < count -> eas_domain M superexp_cut_template (rho i)) ->
  exists n D c (z : eah_carrier M D) (tau : nat -> eah_carrier M D),
    er_zero M (eah_value M D z) /\
    ean_field M c D (eah_value M D z) D /\ ent_tower_trace M c D n D /\
    forall i, i < count -> eao_ordinal M (rho i) (eah_value M D (tau i)) /\
      er_formula_denote (eah_structure M c D n D D z) (fun _ => tau i)
        (h_nat_minus_template margin).
Proof.
  intro Hvals. destruct (eacm_finite_cut_bound M classic HM count rho Hvals) as [k [Hk Hbound]].
  destruct (eacm_margin_tower M classic HM margin k Hk) as (n & D & c & z & Hz & Hhead & Htrace & Hexists).
  destruct (eacm_finite_selection (eah_carrier M D) z
    (fun i a => eao_ordinal M (rho i) (eah_value M D a) /\
      er_formula_denote (eah_structure M c D n D D z) (fun _ => a)
        (h_nat_minus_template margin)) count
    ltac:(intros i Hi; apply Hexists, Hbound, Hi)) as [tau Htau].
  exists n,D,c,z,tau. auto.
Qed.

Print Assumptions eacm_cut_successor.
Print Assumptions eacm_span_cut.
Print Assumptions eacm_finite_cut_bound.
Print Assumptions eacm_margin_tower.
Print Assumptions eacm_finite_selection.
Print Assumptions eacm_parameter_model.
