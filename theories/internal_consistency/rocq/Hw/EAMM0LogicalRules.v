(** Explicit derived logical interfaces for the boundedness normalization.
    Their source schemas are independently MM0 checked and kernel rechecked. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Hilbert Theories EAHilbertMM0Bridge generated.EAMM0LogicalProofs.
Set Implicit Arguments.

Theorem ea_logic_identity p : formula_wf TEA p = true -> Provable TEA (Imp p p).
Proof. apply eamm_id. Qed.
Theorem ea_logic_compose p q r : Provable TEA (Imp p q) -> Provable TEA (Imp q r) ->
  Provable TEA (Imp p r).
Proof.
  intros Hpq Hqr. pose proof (provable_language Hpq) as Hw1.
  pose proof (provable_language Hqr) as Hw2.
  apply andb_true_iff in Hw1 as [Hp Hq]. apply andb_true_iff in Hw2 as [_ Hr].
  exact (@eamm_syl p q r Hp Hq Hr Hqr Hpq).
Qed.
Theorem ea_logic_contrapose p q : Provable TEA (Imp p q) -> Provable TEA (Imp (Not q) (Not p)).
Proof.
  intro H. pose proof (provable_language H) as Hw. apply andb_true_iff in Hw as [Hp Hq].
  exact (D_MP (@eamm_con3 p q Hp Hq) H).
Qed.
Theorem ea_logic_imp_mono p p' q q' :
  Provable TEA (Imp p' p) -> Provable TEA (Imp q q') ->
  Provable TEA (Imp (Imp p q) (Imp p' q')).
Proof.
  intros H1 H2. pose proof (provable_language H1) as Hw1.
  pose proof (provable_language H2) as Hw2.
  apply andb_true_iff in Hw1 as [Hp' Hp]. apply andb_true_iff in Hw2 as [Hq Hq'].
  exact (D_MP (D_MP (@eamm_imim p' p q q' Hp' Hp Hq Hq') H1) H2).
Qed.
Theorem ea_logic_all_mono p q : Provable TEA (Imp p q) -> Provable TEA (Imp (All p) (All q)).
Proof.
  intro H. pose proof (provable_language H) as Hw. apply andb_true_iff in Hw as [Hp Hq].
  apply (D_MP (p:=All (Imp p q))); [|exact (D_Gen H)].
  apply (eamm_axiom (LAllDist p q)); [reflexivity|].
  change ((formula_wf TEA p && formula_wf TEA q) &&
    (formula_wf TEA p && formula_wf TEA q) = true).
  apply andb_true_iff. split; apply andb_true_iff; split; assumption.
Qed.
Theorem ea_logic_double_negation p : formula_wf TEA p = true -> Provable TEA (Imp p (Not (Not p))).
Proof. apply eamm_notnot1. Qed.
Theorem ea_logic_double_negation_elim p : formula_wf TEA p = true -> Provable TEA (Imp (Not (Not p)) p).
Proof. apply eamm_dne. Qed.

Print Assumptions ea_logic_identity.
Print Assumptions ea_logic_compose.
Print Assumptions ea_logic_contrapose.
Print Assumptions ea_logic_imp_mono.
Print Assumptions ea_logic_all_mono.
Print Assumptions ea_logic_double_negation.
Print Assumptions ea_logic_double_negation_elim.
