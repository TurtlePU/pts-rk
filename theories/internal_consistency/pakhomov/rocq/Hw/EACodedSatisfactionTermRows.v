(** Exact native meaning of the two literal coded H term rows. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EANativeDenoteTactics
  EANativeFieldSemantics EAAckermannVBarSyntax EAAckermannVBarSemantics
  EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess
  EACodedSatisfactionConstructorValues.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_local_term M cap D slots stride values c w n B code assignment value :=
  er_formula_denote M (enc_values M [value;assignment;code;cap;D;slots;stride;values;c;w;n;B])
    ecs_term_row_template.

Definition ecs_var_row M cap D slots code assignment value := exists i,
  er_order M i cap /\ ~er_order M slots i /\ eas_var_graph M i code /\ ean_field M assignment D i value.
Definition ecs_vh_row M cap D stride values c w n B code assignment value := exists child,
  er_order M child cap /\ exists x, er_order M x D /\ ~er_order M code child /\ ~er_order M D x /\
    (eas_unary_graph M eap_vh_pattern child code /\ eas_h_typed M true child) /\
    ecs_value M values D stride child assignment x /\ eav_graph M c w n B x value.
Definition ecs_term_row M cap D slots stride values c w n B code assignment value :=
  ~er_order M D value /\ (ecs_var_row M cap D slots code assignment value \/
    ecs_vh_row M cap D stride values c w n B code assignment value).

Section Rows.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Ltac ecs_eval A := unfold ecs_lift; enc_lift_eval A.
Local Opaque eap_h_var_formula ecs_typed_unary_formula ecs_value_formula eav_formula.
Local Ltac ecs_term_atom :=
  first [ eapply (eas_var_graph_denote M classic HM); ecs_eval A
        | eapply (ean_field_denote M classic A); ecs_eval A
        | eapply (ecs_typed_unary_denote M classic HM); ecs_eval A
        | eapply (ecs_value_denote M classic HM); ecs_eval A
        | eapply (eav_graph_denote M classic HM); ecs_eval A
        | eapply (er_le_values M A); ecs_eval A ].
Local Ltac ecs_term_denote := enc_denote M classic A ltac:(ecs_eval A) ltac:(ecs_term_atom).

Theorem ecs_var_row_denote rho tcap tD tsl tc ta tv cap D slots code assignment value :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho tsl slots ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment -> er_term_denote M rho tv value ->
  (er_formula_denote M rho (ecs_var_value_formula tcap tD tsl tc ta tv) <->
   ecs_var_row M cap D slots code assignment value).
Proof.
  intros Hcap HD Hslots Hcode Ha Hv.
  unfold ecs_var_value_formula, ecs_var_row. ecs_term_denote.
Qed.

Theorem ecs_vh_row_denote rho tcap tD ts tt tc tw tn tB tcode ta tv cap D stride values c w n B code assignment value :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt values -> er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B -> er_term_denote M rho tcode code ->
  er_term_denote M rho ta assignment -> er_term_denote M rho tv value ->
  (er_formula_denote M rho (ecs_vh_value_formula tcap tD ts tt tc tw tn tB tcode ta tv) <->
   ecs_vh_row M cap D stride values c w n B code assignment value).
Proof.
  intros Hcap HD Hstride Hvalues Hc Hw Hn HB Hcode Ha Hv.
  unfold ecs_vh_value_formula, ecs_vh_row. ecs_term_denote.
Qed.

Theorem ecs_term_row_denote cap D slots stride values c w n B code assignment value :
  ecs_local_term M cap D slots stride values c w n B code assignment value <->
  ecs_term_row M cap D slots stride values c w n B code assignment value.
Proof.
  unfold ecs_local_term, ecs_term_row_template, ecs_term_row_formula, ecs_term_row.
  enc_denote M classic A ltac:(enc_eval A) ltac:(
    first [ eapply ecs_var_row_denote; enc_eval A
          | eapply ecs_vh_row_denote; enc_eval A
          | eapply (er_le_values M A); enc_eval A ]).
Qed.

End Rows.

Print Assumptions ecs_var_row_denote.
Print Assumptions ecs_vh_row_denote.
Print Assumptions ecs_term_row_denote.
