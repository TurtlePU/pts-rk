(** The explicit bounded invariant used for native term-value transport.
    The output grammar premise allows substitution of arbitrary raw terms:
    the accepted surrounding H result, not the replacement tag, supplies it. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxH EAProofNativeSyntaxTyping EACodedSatisfactionRowsSyntax
  EACodedSatisfactionAccess.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_value_agreement_formula :=
  Imp (le (Var 1) (Var 2)) (Imp (le (Var 0) (Var 2))
    (Imp (eap_h_term_graph (Var 0)) (bounded_forall (Var 3)
      (Iff (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 2) (Var 7) (Var 0))
           (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 1) (Var 8) (Var 0)))))).
Definition eant_value_agreement M cap D stride values left right x y :=
  er_order M x cap -> er_order M y cap -> eas_h_typed M true y ->
  forall v, er_order M v D ->
    (ecs_value M values D stride x left v <-> ecs_value M values D stride y right v).

Theorem eant_value_agreement_delta0 : delta0b TEA eant_value_agreement_formula = true.
Proof. reflexivity. Qed.
Theorem eant_value_agreement_scoped : scoped 8 eant_value_agreement_formula = true.
Proof. reflexivity. Qed.

Section Agreement.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_value_agreement_denote cap D stride values left right x y :
  er_formula_denote M (er_extend M y (er_extend M x (enc_values M [cap;D;stride;values;left;right])))
    eant_value_agreement_formula <-> eant_value_agreement M cap D stride values left right x y.
Proof.
  pose (rho := er_extend M y (er_extend M x (enc_values M [cap;D;stride;values;left;right]))).
  fold rho. unfold eant_value_agreement_formula, eant_value_agreement.
  change ((er_formula_denote M rho (le (Var 1) (Var 2)) ->
    er_formula_denote M rho (le (Var 0) (Var 2)) ->
    er_formula_denote M rho (eap_h_term_graph (Var 0)) ->
    er_formula_denote M rho (bounded_forall (Var 3)
      (Iff (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 2) (Var 7) (Var 0))
           (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 1) (Var 8) (Var 0))))) <->
    (er_order M x cap -> er_order M y cap -> eas_h_typed M true y ->
     forall v, er_order M v D ->
       (ecs_value M values D stride x left v <-> ecs_value M values D stride y right v))).
  rewrite (er_le_values M A rho (Var 1) (Var 2) x cap ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 0) (Var 2) y cap ltac:(enc_eval A) ltac:(enc_eval A)),
    (eas_h_typed_denote M classic HM rho true (Var 0) y ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 3) _ D ltac:(enc_eval A)).
  assert (E : forall v, er_formula_denote M (er_extend M v rho)
      (Iff (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 2) (Var 7) (Var 0))
           (ecs_value_formula (Var 6) (Var 4) (Var 5) (Var 1) (Var 8) (Var 0))) <->
      (ecs_value M values D stride x left v <-> ecs_value M values D stride y right v)).
  { intro v. rewrite (er_iff_denote M classic),
      (ecs_value_denote M classic HM (er_extend M v rho) (Var 6) (Var 4) (Var 5) (Var 2) (Var 7) (Var 0)
        values D stride x left v ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_value_denote M classic HM (er_extend M v rho) (Var 6) (Var 4) (Var 5) (Var 1) (Var 8) (Var 0)
        values D stride y right v ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

End Agreement.
Print Assumptions eant_value_agreement_denote.
