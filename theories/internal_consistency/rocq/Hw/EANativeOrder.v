(** Elementary order theory, proved directly from the original EA model
    axioms by induction on displayed bounded formulas. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeInduction EANativeModelLaws.
Unset Implicit Arguments.

Section Order.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Theorem ean_order_reflexive a : er_order M a a.
Proof.
  apply (ean_definable_induction M classic HM (fun x => er_order M x x)).
  - exists (le (Var 0) (Var 0)), (fun _ => a). split; [reflexivity|].
    intro x. apply ean_le_variables, A.
  - intros z Hz. apply (proj2 (erb_order_zero M B z z Hz)), (er_eq_refl M A).
  - intros x sx Hsx _. apply (proj2 (erb_order_successor M B sx x sx Hsx)).
    right. apply er_eq_refl, A.
Qed.

Theorem ean_zero_le z a : er_zero M z -> er_order M z a.
Proof.
  intro Hz. apply (ean_definable_induction M classic HM (fun x => er_order M z x)).
  - exists (le (Var 1) (Var 0)), (fun _ => z). split; [reflexivity|].
    intro x. apply ean_le_variables, A.
  - intros z' Hz'. apply (proj2 (erb_order_zero M B z z' Hz')).
    exact (er_zero_unique M A z z' Hz Hz').
  - intros x sx Hsx H. apply (proj2 (erb_order_successor M B z x sx Hsx)). now left.
Qed.

Theorem ean_successor_le a b : er_successor M a b -> er_order M a b.
Proof.
  intro H. apply (proj2 (erb_order_successor M B a a b H)).
  left. apply ean_order_reflexive.
Qed.

Lemma ean_successor_equality x y sx sy :
  er_successor M x sx -> er_successor M y sy ->
  (er_equality M sx sy <-> er_equality M x y).
Proof.
  intros Hx Hy. split; [exact (erb_successor_injective M B x y sx sy Hx Hy)|].
  intro E. apply (er_unary_unique M A 0 y sx sy); [|exact Hy].
  apply (proj1 (er_unary_proper M A 0 x y sx sx E (er_eq_refl M A sx))), Hx.
Qed.

Theorem ean_successor_order a b sa sb :
  er_successor M a sa -> er_successor M b sb ->
  (er_order M a b <-> er_order M sa sb).
Proof.
  intros Hsa Hsb. pose (rho := fun _ : nat => a).
  pose (p := Iff (le (Var 1) (Var 0)) (le (succ (Var 1)) (succ (Var 0)))).
  assert (D : forall x sx, er_successor M x sx ->
    (er_formula_denote M (er_extend M x rho) p <->
      (er_order M a x <-> er_order M sa sx))).
  { intros x sx Hsx. unfold p. rewrite (er_iff_denote M classic).
    rewrite (ean_le_variables M A).
    rewrite (er_le_values M A (er_extend M x rho)
      (succ (Var 1)) (succ (Var 0)) sa sx
      (er_fn1_eval M (er_extend M x rho) 0 (Var 1) a sa
        (er_var_eval M A (er_extend M x rho) 1) Hsa)
      (er_fn1_eval M (er_extend M x rho) 0 (Var 0) x sx
        (er_var_eval M A (er_extend M x rho) 0) Hsx)). reflexivity. }
  apply (proj1 (D b sb Hsb)).
  apply (ean_formula_induction M classic HM p eq_refl rho).
  - intros z Hz. destruct (er_unary_total M A 0 z) as [sz Hsz].
    apply (proj2 (D z sz Hsz)).
    rewrite (erb_order_zero M B a z Hz), (erb_order_successor M B sa z sz Hsz),
      (erb_order_zero M B sa z Hz), (ean_successor_equality a z sa sz Hsa Hsz).
    pose proof (erb_successor_nonzero M B a sa z Hsa Hz). tauto.
  - intros x sx Hsx H. destruct (er_unary_total M A 0 sx) as [ssx Hssx].
    apply (proj1 (D x sx Hsx)) in H. apply (proj2 (D sx ssx Hssx)).
    rewrite (erb_order_successor M B a x sx Hsx),
      (erb_order_successor M B sa sx ssx Hssx),
      (ean_successor_equality a sx sa ssx Hsa Hssx). tauto.
Qed.

Theorem ean_successor_strict a b : er_successor M a b -> ~ er_order M b a.
Proof.
  intro Hab. pose (rho := fun _ : nat => a).
  pose (p := Not (le (succ (Var 0)) (Var 0))).
  assert (D : forall x sx, er_successor M x sx ->
    (er_formula_denote M (er_extend M x rho) p <-> ~ er_order M sx x)).
  { intros x sx Hsx. change (~ er_formula_denote M (er_extend M x rho)
      (le (succ (Var 0)) (Var 0)) <-> ~ er_order M sx x).
    rewrite (er_le_values M A (er_extend M x rho) (succ (Var 0)) (Var 0) sx x
      (er_fn1_eval M (er_extend M x rho) 0 (Var 0) x sx
        (er_var_eval M A (er_extend M x rho) 0) Hsx)
      (er_var_eval M A (er_extend M x rho) 0)). reflexivity. }
  apply (proj1 (D a b Hab)).
  apply (ean_formula_induction M classic HM p eq_refl rho).
  - intros z Hz. destruct (er_unary_total M A 0 z) as [sz Hsz].
    apply (proj2 (D z sz Hsz)). rewrite (erb_order_zero M B sz z Hz).
    exact (erb_successor_nonzero M B z sz z Hsz Hz).
  - intros x sx Hsx H. destruct (er_unary_total M A 0 sx) as [ssx Hssx].
    apply (proj1 (D x sx Hsx)) in H. apply (proj2 (D sx ssx Hssx)).
    rewrite <- (ean_successor_order sx x ssx sx Hssx Hsx). exact H.
Qed.

Theorem ean_order_transitive a b c :
  er_order M a b -> er_order M b c -> er_order M a c.
Proof.
  assert (H : forall x, er_order M a b -> er_order M b x -> er_order M a x).
  { apply (ean_definable_induction M classic HM
      (fun x => er_order M a b -> er_order M b x -> er_order M a x)).
    - exists (Imp (le (Var 1) (Var 2)) (Imp (le (Var 2) (Var 0)) (le (Var 1) (Var 0)))),
        (erv_values M a b b b). split; [reflexivity|].
      intro x. change ((er_formula_denote M (er_extend M x (erv_values M a b b b))
        (le (Var 1) (Var 2)) -> er_formula_denote M (er_extend M x (erv_values M a b b b))
        (le (Var 2) (Var 0)) -> er_formula_denote M (er_extend M x (erv_values M a b b b))
        (le (Var 1) (Var 0))) <->
        (er_order M a b -> er_order M b x -> er_order M a x)).
      repeat rewrite (ean_le_variables M A). reflexivity.
    - intros z Hz Hab Hbz. apply (proj1 (erb_order_zero M B b z Hz)) in Hbz.
      apply (proj1 (er_order_proper M A a a b z (er_eq_refl M A a) Hbz)), Hab.
    - intros x sx Hsx IH Hab Hbsx.
      apply (proj1 (erb_order_successor M B b x sx Hsx)) in Hbsx as [Hbx|E].
      + apply (proj2 (erb_order_successor M B a x sx Hsx)). left. now apply IH.
      + apply (proj1 (er_order_proper M A a a b sx (er_eq_refl M A a) E)), Hab. }
  apply H.
Qed.

Theorem ean_order_discrete a b sa : er_successor M a sa -> er_order M a b ->
  er_equality M a b \/ er_order M sa b.
Proof.
  intro Hsa. pose (rho := fun _ : nat => a).
  pose (p := Imp (le (Var 1) (Var 0))
    (Or (Eq (Var 1) (Var 0)) (le (succ (Var 1)) (Var 0)))).
  assert (D : forall x, er_formula_denote M (er_extend M x rho) p <->
    (er_order M a x -> er_equality M a x \/ er_order M sa x)).
  { intro x. unfold p. change ((er_formula_denote M (er_extend M x rho) (le (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M x rho)
        (Or (Eq (Var 1) (Var 0)) (le (succ (Var 1)) (Var 0)))) <->
        (er_order M a x -> er_equality M a x \/ er_order M sa x)).
    rewrite (ean_le_variables M A), (er_or_denote M classic), (ean_eq_variables M A),
      (er_le_values M A (er_extend M x rho) (succ (Var 1)) (Var 0) sa x
        (er_fn1_eval M (er_extend M x rho) 0 (Var 1) a sa
          (er_var_eval M A (er_extend M x rho) 1) Hsa)
        (er_var_eval M A (er_extend M x rho) 0)). reflexivity. }
  apply (proj1 (D b)). apply (ean_formula_induction M classic HM p eq_refl rho).
  - intros z Hz. apply (proj2 (D z)). intro H.
    left. exact (proj1 (erb_order_zero M B a z Hz) H).
  - intros x sx Hsx H. pose proof (proj1 (D x) H) as IH. apply (proj2 (D sx)).
    intro Hasx. apply (proj1 (erb_order_successor M B a x sx Hsx)) in Hasx as [Hax|E].
    + destruct (IH Hax) as [E|Hsa_x]; right.
      * pose proof (proj2 (ean_successor_equality a x sa sx Hsa Hsx) E) as Es.
        apply (proj2 (er_order_proper M A sa sx sx sx Es (er_eq_refl M A sx))).
        apply ean_order_reflexive.
      * apply (proj2 (erb_order_successor M B sa x sx Hsx)). now left.
    + now left.
Qed.

Theorem ean_order_total a b : er_order M a b \/ er_order M b a.
Proof.
  apply (ean_definable_induction M classic HM (fun x => er_order M x b \/ er_order M b x)).
  - exists (Or (le (Var 0) (Var 1)) (le (Var 1) (Var 0))), (fun _ => b).
    split; [reflexivity|]. intro x. rewrite (er_or_denote M classic).
    repeat rewrite (ean_le_variables M A). reflexivity.
  - intros z Hz. left. now apply ean_zero_le.
  - intros x sx Hsx [Hxb|Hbx].
    + destruct (ean_order_discrete x b sx Hsx Hxb) as [E|H]; [right|now left].
      apply (proj1 (er_order_proper M A x b sx sx E (er_eq_refl M A sx))).
      now apply ean_successor_le.
    + right. apply (proj2 (erb_order_successor M B b x sx Hsx)). now left.
Qed.

Theorem ean_order_antisymmetric a b :
  er_order M a b -> er_order M b a -> er_equality M a b.
Proof.
  apply (ean_definable_induction M classic HM
    (fun x => er_order M a x -> er_order M x a -> er_equality M a x)).
  - exists (Imp (le (Var 1) (Var 0)) (Imp (le (Var 0) (Var 1)) (Eq (Var 1) (Var 0)))),
      (fun _ => a). split; [reflexivity|]. intro x.
    change ((er_formula_denote M (er_extend M x (fun _ => a)) (le (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M x (fun _ => a)) (le (Var 0) (Var 1)) ->
      er_formula_denote M (er_extend M x (fun _ => a)) (Eq (Var 1) (Var 0))) <->
      (er_order M a x -> er_order M x a -> er_equality M a x)).
    repeat rewrite (ean_le_variables M A). rewrite (ean_eq_variables M A). reflexivity.
  - intros z Hz Haz _. exact (proj1 (erb_order_zero M B a z Hz) Haz).
  - intros x sx Hsx _ Hasx Hsxa.
    apply (proj1 (erb_order_successor M B a x sx Hsx)) in Hasx as [Hax|E]; [|exact E].
    exfalso. apply (ean_successor_strict x sx Hsx).
    exact (ean_order_transitive sx a x Hsxa Hax).
Qed.

End Order.

Print Assumptions ean_order_reflexive.
Print Assumptions ean_successor_order.
Print Assumptions ean_successor_strict.
Print Assumptions ean_order_transitive.
Print Assumptions ean_order_discrete.
Print Assumptions ean_order_total.
Print Assumptions ean_order_antisymmetric.
