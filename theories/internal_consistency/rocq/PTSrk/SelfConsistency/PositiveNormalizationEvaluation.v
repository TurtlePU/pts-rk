(** Direct execution of finite positive normalization certificates. Accepted
    certificates supply a weak-head fuel bound by their expansion spine.
    No original typed-normalization theorem is invoked. The source coverage
    and native PTS realization of this certificate construction remain open. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectREval DirectRCommonCodes DirectRKernel.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  WeakHeadBottomSeparation.

Module PositiveNormalizationEvaluation.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Lemma atomic_not_lambda a n (A:Term nat n) b :
  checkA (lam A b) a=false.
Proof. destruct a;reflexivity. Qed.

Lemma atomic_head_finished a : forall n(t:Term nat n),
  checkA t a=true -> RkEval.head_step t=None.
Proof.
  induction a as[| |da db|df IH du];intros n t H;destruct t;
    try discriminate;try reflexivity.
  apply andb_true_iff in H as[HF HU].
  pose proof(IH _ _ HF)as HN.
  destruct t1;try reflexivity.
  - rewrite atomic_not_lambda in HF;discriminate.
  - change(option_map(fun f=>app f t2)(RkEval.head_step(app t1_1 t1_2))=None).
    now rewrite HN.
Qed.

(** A witness selects the actual deterministic head step even before the
    annotation/argument evidence is checked. It cannot select another redex. *)
Theorem witness_target_head_step w : forall n(t u:Term nat n),
  witness_target t w=Some u -> RkEval.head_step t=Some u.
Proof.
  induction w as[da du|w IH];intros n t u H;destruct t;try discriminate.
  - destruct t1;try discriminate;inversion H;reflexivity.
  - cbn[witness_target]in H.
    destruct(witness_target t1 w)as[v|]eqn:HT;[|discriminate].
    inversion H;subst u.
    pose proof(IH _ _ _ HT)as HS.
    destruct t1;try discriminate.
    change(option_map(fun f=>app f t2)(RkEval.head_step(app t1_1 t1_2))=
      Some(app v t2));now rewrite HS.
Qed.

Fixpoint head_budget (d:NCert) : nat :=
  match d with NExpand _ q=>S(head_budget q) | _=>0 end.

(** This evaluator follows supplied syntax only. Acceptance is a theorem
    premise, not a test inside the program. Malformed expansion paths fail. *)
Fixpoint evaluate {n}(t:Term nat n)(d:NCert) {struct d} : option(Term nat n) :=
  match d with
  | NExpand w q =>
      match witness_target t w with Some u=>evaluate u q | None=>None end
  | _=>Some t
  end.

Theorem evaluate_accepted d : forall n(t:Term nat n),
  checkN t d=true -> exists u,
    evaluate t d=Some u /\
    RkEval.whnf(head_budget d)t=RkEval.Finished u.
Proof.
  induction d as[a|da IHA db IHB|w q IH];intros n t H.
  - exists t;split;[reflexivity|].
    cbn[head_budget RkEval.whnf RkEval.run_steps].
    now rewrite(atomic_head_finished a n t H).
  - destruct t;try discriminate.
    eexists;split;reflexivity.
  - cbn[checkN]in H.
    destruct(witness_target t w)as[v|]eqn:HT;[|discriminate].
    apply andb_true_iff in H as[HW HQ].
    destruct(IH n v HQ)as[u[HE HN]].
    exists u;split.
    + cbn[evaluate];now rewrite HT.
    + cbn[head_budget RkEval.whnf RkEval.run_steps].
      rewrite(witness_target_head_step w n t v HT);exact HN.
Qed.

Corollary accepted_probe_refutes_bottom t d :
  checkN(WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe t)d=true ->
  ~Core.Typed ε t CommonCodes.Bottom.
Proof.
  intro H.
  destruct(evaluate_accepted d 1
    (WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe t)H)as[u[_ HE]].
  apply WeakHeadBottomSeparation.WeakHeadBottomSeparation.finished_probe_refutes_bottom.
  exists(head_budget d),u;exact HE.
Qed.

End PositiveNormalizationEvaluation.
Print Assumptions PositiveNormalizationEvaluation.witness_target_head_step.
Print Assumptions PositiveNormalizationEvaluation.evaluate_accepted.
Print Assumptions PositiveNormalizationEvaluation.accepted_probe_refutes_bottom.
