(** Concrete H constructor alternatives are disjoint in every original EA
    model, even when the numerical payloads are nonstandard. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeSyntaxConstructors.
Unset Implicit Arguments.

Inductive eas_h_formula_kind := EAS_Eq | EAS_Mem | EAS_Imp | EAS_Not | EAS_All.
Definition eas_h_formula_tag kind : nat := match kind with
  | EAS_Eq => 0%nat | EAS_Mem => 2%nat | EAS_Imp => 4%nat | EAS_Not => 5%nat | EAS_All => 6%nat end.
Definition eas_h_formula_tail kind := match kind with
  | EAS_Eq | EAS_Imp => EAPFork (EAPCode 0) (EAPCode 1)
  | EAS_Mem => EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))
  | EAS_Not | EAS_All => EAPCode 0 end.
Definition eas_h_formula_constructor kind a b c := match kind with
  | EAS_Eq => eap_h_eq_formula a b c
  | EAS_Mem => eap_h_mem_formula a b c
  | EAS_Imp => eap_h_imp_formula a b c
  | EAS_Not => eap_h_not_formula a c
  | EAS_All => eap_h_all_formula a c end.

Lemma eas_h_formula_constructor_pattern kind a b c : eas_h_formula_constructor kind a b c =
  eap_pattern_formula (EAPFork (EAPFixed (Atom (eas_h_formula_tag kind))) (eas_h_formula_tail kind))
    (fun i => match i with O => a | _ => b end) (fun _ => zero) c.
Proof. destruct kind; reflexivity. Qed.

Section NativeTags.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).

Theorem eas_h_formula_kind_unique rho kind kind' a b a' b' c :
  er_formula_denote M rho (eas_h_formula_constructor kind a b c) ->
  er_formula_denote M rho (eas_h_formula_constructor kind' a' b' c) -> kind=kind'.
Proof.
  rewrite !eas_h_formula_constructor_pattern. intros H H'.
  pose proof (eas_pattern_head_unique M classic HM rho (Atom (eas_h_formula_tag kind))
    (Atom (eas_h_formula_tag kind')) (eas_h_formula_tail kind) (eas_h_formula_tail kind')
    (fun i => match i with O => a | _ => b end) (fun _ => zero)
    (fun i => match i with O => a' | _ => b' end) (fun _ => zero) c H H') as E.
  destruct kind,kind'; reflexivity || discriminate E.
Qed.

Theorem eas_h_var_vh_disjoint rho index child out :
  er_formula_denote M rho (eap_h_var_formula index out) ->
  er_formula_denote M rho (eap_h_vh_formula child out) -> False.
Proof.
  intros Hvar Hvh. pose proof (eas_pattern_head_unique M classic HM rho (Atom 0) (Atom 2)
    (EAPNatural 0) (EAPFork (EAPFixed (Atom 0)) (EAPCode 0))
    (fun _ => eap_literal 4%N) (fun _ => index) (fun _ => child) (fun _ => zero) out Hvar Hvh) as E.
  discriminate E.
Qed.

End NativeTags.
Print Assumptions eas_h_formula_kind_unique.
Print Assumptions eas_h_var_vh_disjoint.
