(** Native propositional seeds for the syntactic completeness bridge.
    These are ordinary derivations from the original K/S/LC schemes and
    equality reflexivity.  The context deduction theorem expands them into
    the fixed Hilbert calculus; no semantic completeness is used. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates TheoryHilbertContext.
Import ListNotations.
Set Implicit Arguments.

Definition theory_false : formula := Not (All (Eq (Var 0) (Var 0))).

Section TheorySeeds.
Context (T : theory).

Local Lemma seed_truth : Provable T (All (Eq (Var 0) (Var 0))).
Proof.
  apply D_Gen. eapply D_Ax with (a := LEqRefl (Var 0)). reflexivity.
Qed.

Local Lemma seed_classical Gamma p q :
  formula_wf T p = true -> formula_wf T q = true ->
  theory_context_derives T Gamma (Imp (Imp (Not p) (Not q)) (Imp q p)).
Proof.
  intros Hp Hq. apply TC_theorem. eapply object_checker_sound.
  now apply check_logical_c.
Qed.

(** Contradictory assumptions entail any well-formed formula. *)
Local Lemma seed_contradiction Gamma p q :
  theory_context_derives T Gamma p -> theory_context_derives T Gamma (Not p) ->
  formula_wf T q = true -> theory_context_derives T Gamma q.
Proof.
  intros Hpos Hneg Hq. eapply TC_mp; [|exact Hpos].
  eapply TC_mp; [apply seed_classical|apply theory_context_weaken; [|exact Hneg]].
  - exact Hq.
  - exact (theory_context_language Hpos).
  - exact Hq.
Qed.

(** The fixed falsity is the negation of a proved formula, so LC gives
    reductio directly, without an extra metatheoretic classical premise. *)
Local Lemma seed_reductio Gamma p : formula_wf T p = true ->
  theory_context_derives T (Not p :: Gamma) theory_false -> theory_context_derives T Gamma p.
Proof.
  intros Hp Hfalse. eapply TC_mp; [|apply TC_theorem; exact seed_truth].
  eapply TC_mp; [apply seed_classical; [exact Hp|reflexivity]|].
  apply theory_context_deduction; [exact Hp|exact Hfalse].
Qed.

Local Lemma seed_double_negation p : formula_wf T p = true ->
  Provable T (Imp (Not (Not p)) p).
Proof.
  intro Hp. apply theory_context_empty_provable.
  apply theory_context_deduction; [exact Hp|]. apply seed_reductio; [exact Hp|].
  eapply seed_contradiction with (p := Not p); [| |reflexivity];
    (apply TC_assumption; [simpl; auto|exact Hp]).
Qed.

Theorem theory_provable_explosion p : formula_wf T p = true ->
  Provable T (Imp theory_false p).
Proof.
  intro Hp. apply theory_context_empty_provable.
  apply theory_context_deduction; [reflexivity|].
  eapply seed_contradiction; [apply TC_theorem; exact seed_truth| |exact Hp].
  apply TC_assumption; [simpl; auto|reflexivity].
Qed.

Theorem theory_provable_peirce p q : formula_wf T p = true -> formula_wf T q = true ->
  Provable T (Imp (Imp (Imp p q) p) p).
Proof.
  intros Hp Hq. assert (Himp : formula_wf T (Imp (Imp p q) p) = true)
    by (cbn; now rewrite Hp, Hq).
  apply theory_context_empty_provable. apply theory_context_deduction; [exact Himp|].
  apply seed_reductio; [exact Hp|].
  eapply seed_contradiction with (p := p); [| |reflexivity].
  - eapply TC_mp.
    + apply TC_assumption; [simpl; auto|exact Himp].
    + apply theory_context_deduction; [exact Hp|].
      eapply seed_contradiction with (p := p); [| |exact Hq];
        (apply TC_assumption; [simpl; auto|exact Hp]).
  - apply TC_assumption; [simpl; auto|exact Hp].
Qed.

Theorem theory_provable_imfalse_not p : formula_wf T p = true ->
  Provable T (Imp (Imp p theory_false) (Not p)).
Proof.
  intro Hp. assert (Himp : formula_wf T (Imp p theory_false) = true)
    by (cbn; now rewrite Hp).
  apply theory_context_empty_provable. apply theory_context_deduction; [exact Himp|].
  apply seed_reductio; [exact Hp|].
  eapply TC_mp.
  - apply TC_assumption; [simpl; auto|exact Himp].
  - eapply TC_mp; [apply TC_theorem; exact (seed_double_negation p Hp)|].
    apply TC_assumption; [simpl; auto|exact Hp].
Qed.

Theorem theory_provable_not_imfalse p : formula_wf T p = true ->
  Provable T (Imp (Not p) (Imp p theory_false)).
Proof.
  intro Hp. apply theory_context_empty_provable.
  apply theory_context_deduction; [exact Hp|]. apply theory_context_deduction; [exact Hp|].
  eapply seed_contradiction with (p := p); [| |reflexivity];
    (apply TC_assumption; [simpl; auto|exact Hp]).
Qed.

End TheorySeeds.

Print Assumptions theory_provable_explosion.
Print Assumptions theory_provable_peirce.
Print Assumptions theory_provable_imfalse_not.
Print Assumptions theory_provable_not_imfalse.
