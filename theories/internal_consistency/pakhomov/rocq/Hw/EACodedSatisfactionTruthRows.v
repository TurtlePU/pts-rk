(** Exact native meaning of the five guarded coded truth clauses. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EANativeDenoteTactics
  EAAckermannSyntax EAAckermannBits EAProofSyntaxHConstructors
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess
  EACodedSatisfactionConstructorValues EACodedSatisfactionTruncationSyntax
  EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

(** Literal local truth is defined beside its canonical row meaning, so
    locality can use adequacy rather than repeat syntax normalization. *)
Definition ecs_local_truth M cap D stride values table code assignment :=
  er_formula_denote M (enc_values M [assignment;code;cap;D;stride;values;table]) ecs_truth_row_template.

Definition ecs_atomic_row M (membership : bool) cap D stride values code assignment := exists a,
  er_order M a cap /\ exists b, er_order M b cap /\ exists x, er_order M x D /\ exists y, er_order M y D /\
    ~er_order M code a /\ ~er_order M code b /\
    (eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code /\
      eas_h_typed M true a /\ eas_h_typed M true b) /\
    ~er_order M D x /\ ~er_order M D y /\ ecs_value M values D stride a assignment x /\
    ecs_value M values D stride b assignment y /\
    (if membership then eaa_member M x y else er_equality M x y).
Definition ecs_imp_row M cap stride truths code assignment := exists a,
  er_order M a cap /\ exists b, er_order M b cap /\ ~er_order M code a /\ ~er_order M code b /\
    (eas_binary_graph M eap_imp_pattern a b code /\ eas_h_typed M false a /\ eas_h_typed M false b) /\
    (ecs_truth M truths stride a assignment -> ecs_truth M truths stride b assignment).
Definition ecs_not_row M cap stride truths code assignment := exists a,
  er_order M a cap /\ ~er_order M code a /\
    (eas_unary_graph M eap_not_pattern a code /\ eas_h_typed M false a) /\
    ~ecs_truth M truths stride a assignment.
Definition ecs_all_row M cap D stride truths code assignment := exists a,
  er_order M a cap /\ ~er_order M code a /\
    (eas_unary_graph M eap_all_pattern a code /\ eas_h_typed M false a) /\
    forall x, er_order M x D -> ~er_order M D x -> exists b,
      er_order M b stride /\ ~er_order M stride b /\ ecs_truncated_push M assignment D stride x b /\
      ecs_truth M truths stride a b.
Definition ecs_truth_row M cap D stride values truths code assignment :=
  ecs_atomic_row M false cap D stride values code assignment \/
  ecs_atomic_row M true cap D stride values code assignment \/
  ecs_imp_row M cap stride truths code assignment \/
  ecs_not_row M cap stride truths code assignment \/
  ecs_all_row M cap D stride truths code assignment.

Section Rows.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Ltac ecs_eval A := unfold ecs_lift; enc_lift_eval A.
Local Opaque ecs_typed_unary_formula ecs_typed_binary_formula ecs_value_formula ecs_truth_formula
  eaa_member_formula ecs_truncated_push_formula.
Lemma ecs_atomic_constructor_denote rho (membership : bool) ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (ecs_typed_binary_formula true
    (if membership then eap_h_mem_formula else eap_h_eq_formula) ta tb tc) <->
   eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b c /\
     eas_h_typed M true a /\ eas_h_typed M true b).
Proof. destruct membership; apply (ecs_typed_binary_denote M classic HM). Qed.
Lemma ecs_atomic_test_denote rho (membership : bool) ta tb a b :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  (er_formula_denote M rho (if membership then eaa_member_formula ta tb else Eq ta tb) <->
   (if membership then eaa_member M a b else er_equality M a b)).
Proof. destruct membership; [apply (eaa_member_denote M classic HM)|apply (er_eq_values M A)]. Qed.

(** Each atomic case names its established adequacy theorem. The shared
    normalizer handles only the logical template and bounded binders. *)
Local Ltac ecs_row_atom :=
  first [ eapply (ecs_atomic_constructor_denote); ecs_eval A
        | eapply (ecs_atomic_test_denote); ecs_eval A
        | eapply (ecs_typed_unary_denote M classic HM); ecs_eval A
        | eapply (ecs_typed_binary_denote M classic HM); ecs_eval A
        | eapply (ecs_value_denote M classic HM); ecs_eval A
        | eapply (ecs_truth_denote M classic HM); ecs_eval A
        | eapply (ecs_truncated_push_denote M classic HM); ecs_eval A
        | eapply (er_le_values M A); ecs_eval A ].
Local Ltac ecs_row_denote := enc_denote M classic A ltac:(ecs_eval A) ltac:(ecs_row_atom).

Theorem ecs_atomic_row_denote rho membership tcap tD ts tv tc ta cap D stride values code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tv values -> er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (er_formula_denote M rho (ecs_atomic_truth_formula membership tcap tD ts tv tc ta) <->
   ecs_atomic_row M membership cap D stride values code assignment).
Proof.
  intros Hcap HD Hstride Hvalues Hcode Ha.
  unfold ecs_atomic_truth_formula, ecs_atomic_row. ecs_row_denote.
Qed.

Theorem ecs_imp_row_denote rho tcap ts tt tc ta cap stride truths code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho ts stride -> er_term_denote M rho tt truths ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (er_formula_denote M rho (ecs_imp_truth_formula tcap ts tt tc ta) <->
   ecs_imp_row M cap stride truths code assignment).
Proof.
  intros Hcap Hstride Htruths Hcode Ha.
  unfold ecs_imp_truth_formula, ecs_imp_row. ecs_row_denote.
Qed.

Theorem ecs_not_row_denote rho tcap ts tt tc ta cap stride truths code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho ts stride -> er_term_denote M rho tt truths ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (er_formula_denote M rho (ecs_not_truth_formula tcap ts tt tc ta) <->
   ecs_not_row M cap stride truths code assignment).
Proof.
  intros Hcap Hstride Htruths Hcode Ha.
  unfold ecs_not_truth_formula, ecs_not_row. ecs_row_denote.
Qed.

Theorem ecs_all_row_denote rho tcap tD ts tt tc ta cap D stride truths code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt truths -> er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (er_formula_denote M rho (ecs_all_truth_formula tcap tD ts tt tc ta) <->
   ecs_all_row M cap D stride truths code assignment).
Proof.
  intros Hcap HD Hstride Htruths Hcode Ha.
  unfold ecs_all_truth_formula, ecs_all_row. ecs_row_denote.
Qed.

Theorem ecs_truth_row_denote cap D stride values truths code assignment :
  ecs_local_truth M cap D stride values truths code assignment <->
  ecs_truth_row M cap D stride values truths code assignment.
Proof.
  unfold ecs_local_truth, ecs_truth_row_template, ecs_truth_row_formula, ecs_truth_row.
  enc_denote M classic A ltac:(enc_eval A) ltac:(
    first [ eapply ecs_atomic_row_denote; enc_eval A
          | eapply ecs_imp_row_denote; enc_eval A
          | eapply ecs_not_row_denote; enc_eval A
          | eapply ecs_all_row_denote; enc_eval A ]).
Qed.

End Rows.

Print Assumptions ecs_atomic_row_denote.
Print Assumptions ecs_imp_row_denote.
Print Assumptions ecs_not_row_denote.
Print Assumptions ecs_all_row_denote.
Print Assumptions ecs_truth_row_denote.
