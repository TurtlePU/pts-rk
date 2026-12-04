(** Native propositional seeds for the syntactic completeness bridge.
    These are ordinary derivations from the original K/S/LC schemes and
    equality reflexivity.  The context deduction theorem expands them into
    the fixed Hilbert calculus; no semantic completeness is used. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates HilbertContext.
Import ListNotations.
Set Implicit Arguments.

Definition h_false : formula := Not (All (Eq (Var 0) (Var 0))).

Local Lemma seed_truth : Provable TH (All (Eq (Var 0) (Var 0))).
Proof.
  apply D_Gen. eapply D_Ax with (a := LEqRefl (Var 0)). reflexivity.
Qed.

Local Lemma seed_classical Gamma p q :
  formula_wf TH p = true -> formula_wf TH q = true ->
  h_context_derives Gamma (Imp (Imp (Not p) (Not q)) (Imp q p)).
Proof.
  intros Hp Hq. apply HC_theorem. eapply object_checker_sound.
  now apply check_logical_c.
Qed.

(** Contradictory assumptions entail any well-formed formula. *)
Local Lemma seed_contradiction Gamma p q :
  h_context_derives Gamma p -> h_context_derives Gamma (Not p) ->
  formula_wf TH q = true -> h_context_derives Gamma q.
Proof.
  intros Hpos Hneg Hq. eapply HC_mp; [|exact Hpos].
  eapply HC_mp; [apply seed_classical|apply h_context_weaken; [|exact Hneg]].
  - exact Hq.
  - exact (h_context_language Hpos).
  - exact Hq.
Qed.

(** The fixed falsity is the negation of a proved formula, so LC gives
    reductio directly, without an extra metatheoretic classical premise. *)
Local Lemma seed_reductio Gamma p : formula_wf TH p = true ->
  h_context_derives (Not p :: Gamma) h_false -> h_context_derives Gamma p.
Proof.
  intros Hp Hfalse. eapply HC_mp; [|apply HC_theorem; exact seed_truth].
  eapply HC_mp; [apply seed_classical; [exact Hp|reflexivity]|].
  apply h_context_deduction; [exact Hp|exact Hfalse].
Qed.

Local Lemma seed_double_negation p : formula_wf TH p = true ->
  Provable TH (Imp (Not (Not p)) p).
Proof.
  intro Hp. apply h_context_empty_provable.
  apply h_context_deduction; [exact Hp|]. apply seed_reductio; [exact Hp|].
  eapply seed_contradiction with (p := Not p); [| |reflexivity];
    (apply HC_assumption; [simpl; auto|exact Hp]).
Qed.

Theorem provable_explosion p : formula_wf TH p = true ->
  Provable TH (Imp h_false p).
Proof.
  intro Hp. apply h_context_empty_provable.
  apply h_context_deduction; [reflexivity|].
  eapply seed_contradiction; [apply HC_theorem; exact seed_truth| |exact Hp].
  apply HC_assumption; [simpl; auto|reflexivity].
Qed.

Theorem provable_peirce p q : formula_wf TH p = true -> formula_wf TH q = true ->
  Provable TH (Imp (Imp (Imp p q) p) p).
Proof.
  intros Hp Hq. assert (Himp : formula_wf TH (Imp (Imp p q) p) = true)
    by (cbn; now rewrite Hp, Hq).
  apply h_context_empty_provable. apply h_context_deduction; [exact Himp|].
  apply seed_reductio; [exact Hp|].
  eapply seed_contradiction with (p := p); [| |reflexivity].
  - eapply HC_mp.
    + apply HC_assumption; [simpl; auto|exact Himp].
    + apply h_context_deduction; [exact Hp|].
      eapply seed_contradiction with (p := p); [| |exact Hq];
        (apply HC_assumption; [simpl; auto|exact Hp]).
  - apply HC_assumption; [simpl; auto|exact Hp].
Qed.

Theorem provable_imfalse_not p : formula_wf TH p = true ->
  Provable TH (Imp (Imp p h_false) (Not p)).
Proof.
  intro Hp. assert (Himp : formula_wf TH (Imp p h_false) = true)
    by (cbn; now rewrite Hp).
  apply h_context_empty_provable. apply h_context_deduction; [exact Himp|].
  apply seed_reductio; [exact Hp|].
  eapply HC_mp.
  - apply HC_assumption; [simpl; auto|exact Himp].
  - eapply HC_mp; [apply HC_theorem; exact (seed_double_negation p Hp)|].
    apply HC_assumption; [simpl; auto|exact Hp].
Qed.

Theorem provable_not_imfalse p : formula_wf TH p = true ->
  Provable TH (Imp (Not p) (Imp p h_false)).
Proof.
  intro Hp. apply h_context_empty_provable.
  apply h_context_deduction; [exact Hp|]. apply h_context_deduction; [exact Hp|].
  eapply seed_contradiction with (p := p); [| |reflexivity];
    (apply HC_assumption; [simpl; auto|exact Hp]).
Qed.

Print Assumptions provable_explosion.
Print Assumptions provable_peirce.
Print Assumptions provable_imfalse_not.
Print Assumptions provable_not_imfalse.
