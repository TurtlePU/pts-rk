(** Costed extraction of a literal original small step from the unchanged
    positive certificate's weak-head witness. Ignored normalization payloads
    are not traversed. No typing or successful normalization is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes PositiveNormalizationCertificates.

Module WeakHeadStepExecution.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Fixpoint run {n} (t : Term nat n) (w : WCert) {struct w} : option (StepCode n)*nat :=
  match w with
  | WBeta _ _=>match t with
      | app (lam A b) u=>(Some (Contract A b u),1)
      | _=>(None,1) end
  | WFunction w=>match t with
      | app f u=>let r:=run f w in (option_map (fun p=>AppLeft p u) (fst r),1+snd r)
      | _=>(None,1) end
  end.

Theorem run_target w : forall n (t : Term nat n),
  option_map step_target (fst (run t w))=witness_target t w.
Proof.
  induction w as [da du|w IH];intros n t;destruct t;cbn [run witness_target fst];try reflexivity.
  - destruct t1;reflexivity.
  - rewrite <-IH;destruct (fst (run t1 w));reflexivity.
Qed.
Theorem run_source w : forall n (t : Term nat n) p,
  fst (run t w)=Some p -> step_source p=t.
Proof.
  induction w as [da du|w IH];intros n t p;destruct t;cbn [run fst];try discriminate.
  - destruct t1;try discriminate;intro E;injection E as <-;reflexivity.
  - destruct (fst (run t1 w)) as [q|] eqn:E;cbn [option_map];[|discriminate].
    intro F;injection F as <-;cbn [step_source];rewrite (IH _ t1 q E);reflexivity.
Qed.
Theorem run_complete w n (t u : Term nat n) : witness_target t w=Some u ->
  exists p,fst (run t w)=Some p /\ step_source p=t /\ step_target p=u.
Proof.
  intro E;rewrite <-(run_target w _ t) in E.
  destruct (fst (run t w)) as [p|] eqn:F;cbn [option_map] in E;[|discriminate].
  injection E as E;exists p;split;[reflexivity|split;[exact (run_source w _ t p F)|exact E]].
Qed.
Theorem run_work w : forall n (t : Term nat n),snd (run t w)<=nodes t.
Proof.
  induction w as [da du|w IH];intros n t;pose proof (nodes_positive t).
  all: destruct t;cbn [run snd nodes] in *;try lia.
  - destruct t1;cbn [snd];lia.
  - pose proof (IH _ t1);lia.
Qed.

End WeakHeadStepExecution.
Print Assumptions WeakHeadStepExecution.run_target.
Print Assumptions WeakHeadStepExecution.run_source.
Print Assumptions WeakHeadStepExecution.run_complete.
Print Assumptions WeakHeadStepExecution.run_work.
