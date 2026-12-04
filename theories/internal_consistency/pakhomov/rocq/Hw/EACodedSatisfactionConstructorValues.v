(** Native constructor and lookup congruence used by coded satisfaction.
    All parsing laws here concern the unchanged literal syntax graphs. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EANativeTermAlgebra
  EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxConstructors EAProofNativeSyntaxTags EAProofNativeSyntaxTyping
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_formula_constructor M kind a b c := match kind with
  | EAS_Eq => eas_binary_graph M eap_eq_pattern a b c
  | EAS_Mem => eas_binary_graph M eap_mem_pattern a b c
  | EAS_Imp => eas_binary_graph M eap_imp_pattern a b c
  | EAS_Not => eas_unary_graph M eap_not_pattern a c
  | EAS_All => eas_unary_graph M eap_all_pattern a c end.

Section Values.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_typed_unary_denote rho term_root p ta tc a c :
  er_term_denote M rho ta a -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (ecs_typed_unary_formula term_root (eap_unary_formula p) ta tc) <->
   eas_unary_graph M p a c /\ eas_h_typed M term_root a).
Proof.
  intros Ha Hc. unfold ecs_typed_unary_formula. rewrite (er_and_denote M classic),
    (eas_unary_graph_denote M classic HM rho p ta tc a c Ha Hc),
    (eas_h_typed_denote M classic HM rho term_root ta a Ha). reflexivity.
Qed.

Theorem ecs_typed_binary_denote rho term_root p ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (ecs_typed_binary_formula term_root (eap_binary_formula p) ta tb tc) <->
   eas_binary_graph M p a b c /\ eas_h_typed M term_root a /\ eas_h_typed M term_root b).
Proof.
  intros Ha Hb Hc. unfold ecs_typed_binary_formula. rewrite !(er_and_denote M classic),
    (eas_binary_graph_denote M classic HM rho p ta tb tc a b c Ha Hb Hc),
    (eas_h_typed_denote M classic HM rho term_root ta a Ha),
    (eas_h_typed_denote M classic HM rho term_root tb b Hb). reflexivity.
Qed.

Theorem ecs_formula_constructor_denote rho kind ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eas_h_formula_constructor kind ta tb tc) <->
   ecs_formula_constructor M kind a b c).
Proof.
  intros Ha Hb Hc. destruct kind; cbn [eas_h_formula_constructor ecs_formula_constructor];
    [apply eas_binary_graph_denote | apply eas_binary_graph_denote | apply eas_binary_graph_denote |
     apply eas_unary_graph_denote | apply eas_unary_graph_denote]; assumption.
Qed.

Theorem ecs_formula_kind_unique kind kind' a b a' b' c :
  ecs_formula_constructor M kind a b c -> ecs_formula_constructor M kind' a' b' c -> kind=kind'.
Proof.
  intros H H'. pose (rho := enc_values M [a;b;a';b';c]).
  apply (eas_h_formula_kind_unique M classic HM rho kind kind' (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)).
  - exact (proj2 (ecs_formula_constructor_denote rho kind (Var 0) (Var 1) (Var 4) a b c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) H).
  - exact (proj2 (ecs_formula_constructor_denote rho kind' (Var 2) (Var 3) (Var 4) a' b' c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) H').
Qed.

Theorem ecs_unary_graph_injective tags a b c :
  eas_unary_graph M (eas_spine_pattern tags) a c -> eas_unary_graph M (eas_spine_pattern tags) b c ->
  er_equality M a b.
Proof.
  intros Ha Hb. pose (rho := enc_values M [a;b;c]).
  pose proof (eas_spine_injective M classic HM rho tags (Var 0) (Var 1) (Var 2)
    (proj2 (eas_unary_graph_denote M classic HM rho (eas_spine_pattern tags) (Var 0) (Var 2) a c
      ltac:(enc_eval A) ltac:(enc_eval A)) Ha)
    (proj2 (eas_unary_graph_denote M classic HM rho (eas_spine_pattern tags) (Var 1) (Var 2) b c
      ltac:(enc_eval A) ltac:(enc_eval A)) Hb)) as E.
  exact (proj1 (er_eq_values M A rho (Var 0) (Var 1) a b ltac:(enc_eval A) ltac:(enc_eval A)) E).
Qed.

Theorem ecs_var_vh_disjoint n child c : eas_var_graph M n c -> eas_unary_graph M eap_vh_pattern child c -> False.
Proof.
  intros Hvar Hvh. pose (rho := enc_values M [n;child;c]).
  apply (eas_h_var_vh_disjoint M classic HM rho (Var 0) (Var 1) (Var 2)).
  - exact (proj2 (eas_var_graph_denote M classic HM rho (Var 0) (Var 2) n c
      ltac:(enc_eval A) ltac:(enc_eval A)) Hvar).
  - exact (proj2 (eas_unary_graph_denote M classic HM rho eap_vh_pattern (Var 1) (Var 2) child c
      ltac:(enc_eval A) ltac:(enc_eval A)) Hvh).
Qed.

Theorem ecs_value_proper table D stride code code' assignment assignment' value value' :
  er_equality M code code' -> er_equality M assignment assignment' -> er_equality M value value' ->
  (ecs_value M table D stride code assignment value <-> ecs_value M table D stride code' assignment' value').
Proof.
  intros Ec Ea Ev.
  pose (rho := enc_values M [table;D;stride;code;assignment;value]).
  pose (tau := enc_values M [table;D;stride;code';assignment';value']).
  rewrite <- (ecs_value_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)
    table D stride code assignment value ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ecs_value_denote M classic HM tau (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)
    table D stride code' assignment' value' ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|[|[|j]]]]]]; cbn [rho tau enc_values nth]; assumption || apply er_eq_refl, A.
Qed.

Theorem ecs_truth_proper table stride code code' assignment assignment' :
  er_equality M code code' -> er_equality M assignment assignment' ->
  (ecs_truth M table stride code assignment <-> ecs_truth M table stride code' assignment').
Proof.
  intros Ec Ea. pose (rho := enc_values M [table;stride;code;assignment]).
  pose (tau := enc_values M [table;stride;code';assignment']).
  rewrite <- (ecs_truth_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) table stride code assignment
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ecs_truth_denote M classic HM tau (Var 0) (Var 1) (Var 2) (Var 3) table stride code' assignment'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|j]]]]; cbn [rho tau enc_values nth]; assumption || apply er_eq_refl, A.
Qed.

End Values.

Print Assumptions ecs_formula_kind_unique.
Print Assumptions ecs_unary_graph_injective.
Print Assumptions ecs_var_vh_disjoint.
Print Assumptions ecs_value_proper.
Print Assumptions ecs_truth_proper.
