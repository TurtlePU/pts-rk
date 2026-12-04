(** Uniform coded separation.  The defining predicate is an actual Delta0
    query of the truth table after a bounded assignment update.  The formula
    code and every resource parameter may be nonstandard model elements. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EAAckermannComprehension EACodedSatisfactionAssignments
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTruncationSyntax EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_update_truth_formula D stride truths predicate assignment value := bounded_exists stride
  (And (Not (le (ren_term S stride) (Var 0)))
    (And (ecs_truncated_push_formula (ren_term S assignment) (ren_term S D) (ren_term S stride)
        (ren_term S value) (Var 0))
      (ecs_truth_formula (ren_term S truths) (ren_term S stride) (ren_term S predicate) (Var 0)))).
Definition ecs_update_truth_template :=
  ecs_update_truth_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 0).
Theorem ecs_update_truth_delta0 : delta0b TEA ecs_update_truth_template = true.
Proof. reflexivity. Qed.
Theorem ecs_update_truth_scoped : scoped 6 ecs_update_truth_template = true.
Proof. reflexivity. Qed.

Definition ecs_update_truth M D stride truths predicate assignment value := exists b,
  ~er_order M stride b /\ ecs_truncated_push M assignment D stride value b /\
    ecs_truth M truths stride predicate b.

Section Separation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque ecs_truncated_push_formula ecs_truth_formula.

Theorem ecs_update_truth_denote rho tD ts tt tp ta tv D stride truths predicate assignment value :
  er_term_denote M rho tD D -> er_term_denote M rho ts stride -> er_term_denote M rho tt truths ->
  er_term_denote M rho tp predicate -> er_term_denote M rho ta assignment -> er_term_denote M rho tv value ->
  (er_formula_denote M rho (ecs_update_truth_formula tD ts tt tp ta tv) <->
   ecs_update_truth M D stride truths predicate assignment value).
Proof.
  intros HD Hstride Htruths Hp Ha Hv. unfold ecs_update_truth_formula.
  rewrite (enc_bounded_exists_denote M classic A rho ts _ stride Hstride).
  assert (E : forall b, er_formula_denote M (er_extend M b rho)
    (And (Not (le (ren_term S ts) (Var 0)))
      (And (ecs_truncated_push_formula (ren_term S ta) (ren_term S tD) (ren_term S ts)
          (ren_term S tv) (Var 0))
        (ecs_truth_formula (ren_term S tt) (ren_term S ts) (ren_term S tp) (Var 0)))) <->
    ~er_order M stride b /\ ecs_truncated_push M assignment D stride value b /\ ecs_truth M truths stride predicate b).
  { intro b. rewrite !(er_and_denote M classic),
      (ecs_truncated_push_denote M classic HM (er_extend M b rho) (ren_term S ta) (ren_term S tD) (ren_term S ts)
        (ren_term S tv) (Var 0) assignment D stride value b ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_truth_denote M classic HM (er_extend M b rho) (ren_term S tt) (ren_term S ts) (ren_term S tp) (Var 0)
        truths stride predicate b ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    change (((~er_formula_denote M (er_extend M b rho) (le (ren_term S ts) (Var 0))) /\
      ecs_truncated_push M assignment D stride value b /\ ecs_truth M truths stride predicate b) <->
      ~er_order M stride b /\ ecs_truncated_push M assignment D stride value b /\ ecs_truth M truths stride predicate b).
    now rewrite (er_le_values M A (er_extend M b rho) (ren_term S ts) (Var 0) stride b ltac:(enc_eval A) ltac:(enc_eval A)). }
  setoid_rewrite E. unfold ecs_update_truth. split.
  - intros [b [_ H]]. now exists b.
  - intros [b [Hb H]]. exists b. split; [exact (ecs_strict_weak M classic HM b stride Hb)|auto].
Qed.

Theorem ecs_update_truth_template_denote D stride truths predicate assignment value :
  er_formula_denote M (er_extend M value (enc_values M [D;stride;truths;predicate;assignment])) ecs_update_truth_template <->
  ecs_update_truth M D stride truths predicate assignment value.
Proof. unfold ecs_update_truth_template. apply ecs_update_truth_denote; enc_eval A. Qed.

Theorem ecs_update_truth_at_push D k stride truths predicate assignment x b :
  ecs_capacity M D k stride -> ~er_order M D x -> ecs_truncated_push M assignment D stride x b ->
  (ecs_update_truth M D stride truths predicate assignment x <-> ecs_truth M truths stride predicate b).
Proof.
  intros Hcapacity Hx Hpush. split.
  - intros [u [Hu [Hupush Htruth]]].
    exact (proj1 (ecs_truth_proper M classic HM truths stride predicate predicate u b
      (er_eq_refl M A predicate) (ecs_truncated_push_unique M classic HM assignment D stride x u b Hx Hupush Hpush)) Htruth).
  - intro Htruth. exists b. split; [exact (ecs_truncated_push_bound M classic HM assignment D stride x b k Hcapacity Hx Hpush)|auto].
Qed.

Theorem ecs_coded_subset_comprehension D stride truths predicate assignment a :
  exists b, er_order M b a /\ forall x,
    (eaa_member M x b <-> eaa_member M x a /\ ecs_update_truth M D stride truths predicate assignment x).
Proof.
  destruct (eaa_subset_comprehension M classic HM ecs_update_truth_template
    (enc_values M [D;stride;truths;predicate;assignment]) a ecs_update_truth_delta0) as [b [Hb Hmembers]].
  exists b. split; [exact Hb|]. intro x. rewrite Hmembers, ecs_update_truth_template_denote. reflexivity.
Qed.

Theorem ecs_coded_separation D k stride truths predicate assignment a :
  ecs_capacity M D k stride -> ~er_order M D a ->
  exists b, er_order M b a /\ ~er_order M D b /\ forall x, ~er_order M D x -> forall updated,
    ecs_truncated_push M assignment D stride x updated ->
    (eaa_member M x b <-> eaa_member M x a /\ ecs_truth M truths stride predicate updated).
Proof.
  intros Hcapacity Ha. destruct (ecs_coded_subset_comprehension D stride truths predicate assignment a) as [b [Hb Hmembers]].
  exists b. split; [exact Hb|]. split.
  - intro Hbad. exact (Ha (ean_order_transitive M classic HM D b a Hbad Hb)).
  - intros x Hx updated Hpush. rewrite Hmembers,
      (ecs_update_truth_at_push D k stride truths predicate assignment x updated Hcapacity Hx Hpush). reflexivity.
Qed.

End Separation.

Print Assumptions ecs_update_truth_delta0.
Print Assumptions ecs_update_truth_scoped.
Print Assumptions ecs_update_truth_denote.
Print Assumptions ecs_coded_subset_comprehension.
Print Assumptions ecs_coded_separation.
