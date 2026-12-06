(** Recover open Hilbert theorems from the answer-relative semantics by
    closing exactly the free slots and reopening them with fresh variables. *)
From Hw Require Import Syntax Theories Hilbert HilbertContext HilbertSubstitution.
From Pi1Limits Require RelativeRecovery ExplodingH ForwardInduction RelativeCardInduction.
Unset Implicit Arguments.

Lemma open_all p : Provable TH (All p) -> Provable TH p.
Proof.
  intro pr. pose proof (@h_provable_renaming _ S pr) as lifted.
  change (Provable TH (All (ren (up_ren S) p))) in lifted.
  pose proof (@h_context_all_elim nil _ (Var 0) (@HC_theorem nil _ lifted) eq_refl) as body.
  apply h_context_empty_provable. unfold subst0 in body. rewrite subst_ren in body.
  replace (subst (fun i => single (Var 0) (up_ren S i)) p) with p in body;[exact body|].
  rewrite <- (subst_id p) at 1. apply subst_ext. intros [|i]; reflexivity.
Qed.

Lemma complete_open k p (sc : scoped k p = true) (wf : formula_wf TH p = true) :
  (forall B M, RelativeRecovery.laws B M -> forall v, RelativeRecovery.interpret B M v p) ->
  Provable TH p.
Proof.
  revert p sc wf. induction k as [|k ih];intros p sc wf valid.
  - exact (ExplodingH.completeness p wf sc valid).
  - apply open_all,(ih (All p) sc wf). intros B M hm v x. apply valid,hm.
Qed.

Theorem hilbert_regularity : Provable TH ForwardInduction.regularity.
Proof.
  apply (complete_open 1);[reflexivity|reflexivity|]. intros B M hm v.
  apply (proj2 (RelativeCardInduction.regular_reads B M v)),RelativeCardInduction.regularity,hm.
Qed.
Print Assumptions hilbert_regularity.
