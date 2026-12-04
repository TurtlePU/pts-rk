(** The exact bounded-EA relation used to synchronize ordinal traces with
    the fixed full-NAT addition graph of the actual bounded H model. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories HFullNatGraphs EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EANativeOrder
  EANativeFieldSemantics EANativeRelationTrace EAAckermannModelCarrier
  EAAckermannInterpretationSyntax EAAckermannInterpretation
  EAAckermannOrdinalSemantics EAAckermannOrdinalOrder.
Import ListNotations.
Unset Implicit Arguments.

Definition eoa_add_slots i := match i with 0 => Var 7 | 1 => Var 1 | _ => Var 0 end.
Definition eoa_add_relation_formula := eai_formula (Var 2) (Var 3) (Var 4) (Var 5) (Var 6)
  eoa_add_slots h_full_nat_add_template.
Definition eoa_add_parameters M c w n B D a := enc_values M [c;w;n;B;D;a].

Lemma eoa_add_relation_delta0 : delta0b TEA eoa_add_relation_formula = true.
Proof. apply eai_formula_delta0; try reflexivity. intros [|[|i]]; reflexivity. Qed.
Lemma eoa_add_relation_scoped : scoped 8 eoa_add_relation_formula = true.
Proof.
  apply (eai_formula_scoped h_full_nat_add_template 3 8);
    try exact h_full_nat_add_template_scoped; try reflexivity.
  intros [|[|i]] _; reflexivity.
Qed.

Section AdditionSyntax.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eoa_add_relation_denote c w n B D (z a x y : eah_carrier M D) :
  enrt_relation M (eoa_add_parameters M c w n B D (eah_value M D a)) eoa_add_relation_formula
    (eah_value M D x) (eah_value M D y) <->
  er_formula_denote (eah_structure M c w n B D z)
    (fun i => match i with 0 => a | 1 => x | _ => y end) h_full_nat_add_template.
Proof.
  unfold enrt_relation, eoa_add_relation_formula.
  apply (eai_formula_denote M classic HM c w n B D z h_full_nat_add_template
    h_full_nat_add_template_language); try (enc_eval A).
  intros [|[|i]]; unfold eoa_add_slots; enc_eval A.
Qed.

Theorem eao_trace_below_head c w n B z head D i x : er_zero M z ->
  eao_trace M c w n B -> ean_field M c w z head -> ~er_order M D head ->
  er_order M i n -> ean_field M c w i x -> ~er_order M D x.
Proof.
  intros Hz Htrace Hhead HheadD Hi Hx HDx. apply HheadD.
  apply (ean_order_transitive M classic HM D x head HDx).
  exact (proj1 (eao_trace_field_order M classic HM c w n B z i head x Htrace
    (ean_zero_le M classic HM z n Hz) Hi Hhead Hx) (ean_zero_le M classic HM z i Hz)).
Qed.

End AdditionSyntax.
Print Assumptions eoa_add_relation_delta0.
Print Assumptions eoa_add_relation_denote.
Print Assumptions eao_trace_below_head.
