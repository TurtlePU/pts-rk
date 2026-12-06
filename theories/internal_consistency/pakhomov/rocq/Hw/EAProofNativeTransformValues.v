(** Native value interfaces for the frozen transformation diagrams.  Pair
    addresses and all template parameters range over arbitrary EA carriers. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EAProofSyntaxPatterns EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofNativeSyntaxPatterns.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_pvalue M p a b f c := eas_pattern_values M p
  (fun i => match i with O => a | _ => b end) (fun _ => f) c.
Definition eant_pair M C x y index := exists sc product,
  er_successor M C sc /\ er_multiplication M x sc product /\ er_addition M product y index.
Definition eant_triple M C d x y index := exists dx, eant_pair M C d x dx /\ eant_pair M C dx y index.
Definition eant_selected2 M table C x y := exists index, eant_pair M C x y index /\ eaa_member M index table.
Definition eant_selected3 M table C d x y := exists index, eant_triple M C d x y index /\ eaa_member M index table.
Definition eant_values M (r d n o : er_carrier M) i :=
  match i with O => o | S O => n | S (S O) => d | _ => r end.
Definition eant_variable M R r d n o := er_formula_denote M (eant_values M r d n o) R.
Fixpoint eant_witnesses M k cap rho p : Prop := match k with
  | O => er_formula_denote M rho p
  | S j => exists x, er_order M x cap /\ eant_witnesses M j cap (er_extend M x rho) p end.

Ltac eant_eval A := cbn [eapt_lift]; enc_eval A.

Section NativeTransformValues.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_pform_denote rho p ta tb tf tc a b f c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  er_term_denote M rho tf f -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eapt_pform p ta tb tf tc) <-> eant_pvalue M p a b f c).
Proof.
  intros Ha Hb Hf Hc. apply eas_pattern_values_denote; try assumption.
  - intros [|i]; assumption.
  - intro i; exact Hf.
Qed.

Theorem eant_pair_denote rho tC tx ty C x y index : er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_term_denote M rho (eapt_pair_term tC tx ty) index <-> eant_pair M C x y index).
Proof.
  intros HC Hx Hy. destruct (er_unary_total M A 0 C) as [sc Hsc],
    (er_binary_total M A 1 x sc) as [product Hproduct].
  unfold eapt_pair_term. rewrite (erv_binary M A rho 0 (mul tx (succ tC)) ty product y index
    ltac:(enc_eval A) Hy). unfold eant_pair. split.
  - intro Hi. exists sc,product. auto.
  - intros [sc' [p' [Hsc' [Hp' Hi]]]].
    pose proof (er_unary_unique M A 0 C sc sc' Hsc Hsc') as Es.
    pose proof (proj2 (er_binary_proper M A 1 x x sc sc' p' p'
      (er_eq_refl M A x) Es (er_eq_refl M A p')) Hp') as Hp.
    exact (proj2 (er_binary_proper M A 0 product p' y y index index
      (er_binary_unique M A 1 x sc product p' Hproduct Hp)
      (er_eq_refl M A y) (er_eq_refl M A index)) Hi).
Qed.

Theorem eant_triple_denote rho tC td tx ty C d x y index :
  er_term_denote M rho tC C -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_term_denote M rho (eapt_triple_term tC td tx ty) index <-> eant_triple M C d x y index).
Proof.
  intros HC Hd Hx Hy. unfold eapt_triple_term.
  destruct (er_term_total M A rho (eapt_pair_term tC td tx)) as [dx Hdx].
  rewrite (eant_pair_denote rho tC (eapt_pair_term tC td tx) ty C dx y index HC Hdx Hy).
  assert (Hpair : eant_pair M C d x dx) by (exact (proj1 (eant_pair_denote rho tC td tx C d x dx HC Hd Hx) Hdx)).
  unfold eant_triple. split; [intro H; exists dx; auto|].
  intros [dx' [Hdx' H]].
  apply (proj2 (eant_pair_denote rho tC (eapt_pair_term tC td tx) ty C dx' y index HC
    (proj2 (eant_pair_denote rho tC td tx C d x dx' HC Hd Hx) Hdx') Hy)) in H.
  exact (proj1 (eant_pair_denote rho tC (eapt_pair_term tC td tx) ty C dx y index HC Hdx Hy) H).
Qed.

Theorem eant_selected2_denote rho tt tC tx ty table C x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_selected2 tt tC tx ty) <-> eant_selected2 M table C x y).
Proof.
  intros Ht HC Hx Hy. destruct (er_term_total M A rho (eapt_pair_term tC tx ty)) as [index Hi].
  unfold eapt_selected2. rewrite (eaa_member_denote M classic HM rho (eapt_pair_term tC tx ty) tt index table Hi Ht).
  unfold eant_selected2. split.
  - intro H. exists index. split; [exact (proj1 (eant_pair_denote rho tC tx ty C x y index HC Hx Hy) Hi)|exact H].
  - intros [j [Hj Hb]]. apply (proj1 (eaa_member_proper M classic HM j index table table
      (er_term_unique M A rho (eapt_pair_term tC tx ty) j index
        (proj2 (eant_pair_denote rho tC tx ty C x y j HC Hx Hy) Hj) Hi) (er_eq_refl M A table))), Hb.
Qed.
Theorem eant_selected3_denote rho tt tC td tx ty table C d x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_selected3 tt tC td tx ty) <-> eant_selected3 M table C d x y).
Proof.
  intros Ht HC Hd Hx Hy. destruct (er_term_total M A rho (eapt_triple_term tC td tx ty)) as [index Hi].
  unfold eapt_selected3. rewrite (eaa_member_denote M classic HM rho (eapt_triple_term tC td tx ty) tt index table Hi Ht).
  unfold eant_selected3. split.
  - intro H. exists index. split; [exact (proj1 (eant_triple_denote rho tC td tx ty C d x y index HC Hd Hx Hy) Hi)|exact H].
  - intros [j [Hj Hb]]. apply (proj1 (eaa_member_proper M classic HM j index table table
      (er_term_unique M A rho (eapt_triple_term tC td tx ty) j index
        (proj2 (eant_triple_denote rho tC td tx ty C d x y j HC Hd Hx Hy) Hj) Hi) (er_eq_refl M A table))), Hb.
Qed.

Theorem eant_apply_denote rho R tr td tn to r d n o :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tn n -> er_term_denote M rho to o ->
  (er_formula_denote M rho (eapt_apply R tr td tn to) <-> eant_variable M R r d n o).
Proof.
  intros Hr Hd Hn Ho. apply er_formula_denote_subst; [exact A|].
  intros [|[|[|i]]]; assumption.
Qed.

Theorem eant_exists_denote k rho cap b p : er_term_denote M rho cap b ->
  (er_formula_denote M rho (eapt_exists k cap p) <-> eant_witnesses M k b rho p).
Proof.
  revert rho cap. induction k; intros rho cap Hcap; cbn [eapt_exists eant_witnesses]; [reflexivity|].
  rewrite (enc_bounded_exists_denote M classic A rho cap _ b Hcap).
  setoid_rewrite (fun x => IHk (er_extend M x rho) (ren_term S cap) ltac:(enc_eval A)). reflexivity.
Qed.

End NativeTransformValues.
Print Assumptions eant_pform_denote.
Print Assumptions eant_selected2_denote.
Print Assumptions eant_selected3_denote.
Print Assumptions eant_apply_denote.
Print Assumptions eant_exists_denote.
