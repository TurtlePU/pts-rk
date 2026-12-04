(** Literal H term rows depend only on fields at earlier code addresses. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EANativeDenoteTactics
  EAAckermannVBarSyntax EAProofSyntaxHConstructors EACodedSatisfactionRowsSyntax
  EACodedSatisfactionAccess EACodedSatisfactionLocality EACodedSatisfactionTermRows.
Import ListNotations.
Unset Implicit Arguments.

(** Compatibility alias for the literal template now defined with its adequacy. *)
Definition ecs_local_term := @EACodedSatisfactionTermRows.ecs_local_term.

Lemma ecs_term_row_template_ren f : ren f ecs_term_row_template =
  ecs_term_row_formula (Var (f 3)) (Var (f 4)) (Var (f 5)) (Var (f 6)) (Var (f 7))
    (Var (f 8)) (Var (f 9)) (Var (f 10)) (Var (f 11)) (Var (f 2)) (Var (f 1)) (Var (f 0)).
Proof. reflexivity. Qed.

Section Locality.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Ltac ecs_eval A := repeat rewrite ecs_lift_succ; rewrite ?ecs_lift_zero; enc_eval A.
Local Opaque ecs_value_formula eap_h_vh_formula eav_formula.
Local Opaque ecs_typed_unary_formula ecs_typed_binary_formula.

Lemma ecs_vh_value_local rho tcap tD ts tt tu tc tw tn tB tcode ta tv cap D stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tcode code -> er_term_denote M rho ta assignment ->
  ~er_order M stride assignment ->
  (forall child a v, ~er_order M code child -> ~er_order M stride a ->
    (ecs_value M T D stride child a v <-> ecs_value M U D stride child a v)) ->
  (er_formula_denote M rho (ecs_vh_value_formula tcap tD ts tt tc tw tn tB tcode ta tv) <->
   er_formula_denote M rho (ecs_vh_value_formula tcap tD ts tu tc tw tn tB tcode ta tv)).
Proof.
  intros Hcap HD Hs HT HU Hcode Ha Hsmall Hlocal. unfold ecs_vh_value_formula.
  rewrite !(enc_bounded_exists_denote M classic A rho tcap _ cap Hcap).
  apply ecs_exists_guard; intros child Hchild.
  rewrite !(enc_bounded_exists_denote M classic A _ _ _ D) by ecs_eval A.
  apply ecs_exists_guard; intros x Hx.
  rewrite !(er_and_denote M classic), !enc_not_denote.
  rewrite (er_le_values M A _ _ _ code child) by ecs_eval A.
  apply ecs_and_guard; intro Hless.
  apply and_iff_compat_l, and_iff_compat_l, and_iff_compat_r.
  rewrite !(ecs_value_denote M classic HM) by ecs_eval A.
  exact (Hlocal child assignment x Hless Hsmall).
Qed.

Lemma ecs_term_row_local rho tcap tD tsl ts tt tu tc tw tn tB tcode ta tv cap D stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tcode code -> er_term_denote M rho ta assignment ->
  ~er_order M stride assignment ->
  (forall child a v, ~er_order M code child -> ~er_order M stride a ->
    (ecs_value M T D stride child a v <-> ecs_value M U D stride child a v)) ->
  (er_formula_denote M rho (ecs_term_row_formula tcap tD tsl ts tt tc tw tn tB tcode ta tv) <->
   er_formula_denote M rho (ecs_term_row_formula tcap tD tsl ts tu tc tw tn tB tcode ta tv)).
Proof.
  intros Hcap HD Hs HT HU Hcode Ha Hsmall Hlocal. unfold ecs_term_row_formula.
  rewrite !(er_and_denote M classic), !(er_or_denote M classic).
  rewrite (ecs_vh_value_local rho tcap tD ts tt tu tc tw tn tB tcode ta tv cap D stride T U code assignment
    Hcap HD Hs HT HU Hcode Ha Hsmall Hlocal). reflexivity.
Qed.

Theorem ecs_local_term_bound cap D slots stride values c w n B code assignment value :
  ecs_local_term M cap D slots stride values c w n B code assignment value -> ~er_order M D value.
Proof.
  rewrite (ecs_term_row_denote M classic HM). intros [H _]. exact H.
Qed.

Theorem ecs_local_term_proper cap D slots stride values c w n B code code' a a' value value' :
  er_equality M code code' -> er_equality M a a' -> er_equality M value value' ->
  (ecs_local_term M cap D slots stride values c w n B code a value <->
   ecs_local_term M cap D slots stride values c w n B code' a' value').
Proof.
  intros Ec Ea Ev. apply (er_formula_valuation_proper M A).
  intros [|[|[|j]]]; cbn [enc_values nth]; assumption || apply er_eq_refl, A.
Qed.

Theorem ecs_local_term_local cap D slots stride T U c w n B code assignment value :
  ~er_order M stride assignment ->
  (forall child a v, ~er_order M code child -> ~er_order M stride a ->
    (ecs_value M T D stride child a v <-> ecs_value M U D stride child a v)) ->
  (ecs_local_term M cap D slots stride T c w n B code assignment value <->
   ecs_local_term M cap D slots stride U c w n B code assignment value).
Proof.
  intros Hsmall Hlocal. rewrite !(ecs_term_row_denote M classic HM).
  unfold ecs_term_row. apply and_iff_compat_l, enc_or_iff; [reflexivity|].
  unfold ecs_vh_row. apply ecs_exists_guard; intros child Hchild.
  apply ecs_exists_guard; intros x Hx. apply ecs_and_guard; intro Hless.
  apply and_iff_compat_l, and_iff_compat_l, and_iff_compat_r.
  exact (Hlocal child assignment x Hless Hsmall).
Qed.

End Locality.

Print Assumptions ecs_local_term_bound.
Print Assumptions ecs_local_term_proper.
Print Assumptions ecs_local_term_local.
