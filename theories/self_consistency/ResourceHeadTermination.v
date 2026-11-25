(** An accepted resource certificate supplies a concrete weak-head fuel bound.
    Every successful computed certificate step strictly decreases its actual
    structural size, independently of acceptance. Acceptance supplies the next
    computed step and survives it, so no reduction schedule or normalization
    theorem is assumed. The bound counts certificate nodes and head steps;
    it is not a bound on machine time or the size of the changing source term.

    These are external Rocq operational/typing theorems. In particular, the
    final probe corollary does not construct resource acceptance from original
    PTS typing, and does not construct an internal consistency inhabitant. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceSubstitutionComputedBeta ResourceSubstitutionComputedHead
  ResourceSubstitutionDescent WeakHeadBottomSeparation.
Import ListNotations.

Module ResourceHeadTermination.
Import ResourceTyping.ResourceTyping
  ResourceSubstitutionComputedBeta.ResourceSubstitutionComputedBeta
  ResourceSubstitutionComputedHead.ResourceSubstitutionComputedHead.

Theorem proof_step_decreases depth : forall n(M:Term nat n)input output,
  proof_step depth M input=Some output ->
  code_size output<code_size input.
Proof.
  induction depth as[|depth IH];intros n M input output H.
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    destruct f as[r|D B|i|ann body|f v];try discriminate.
    cbn[proof_step]in H.
    destruct(contract_beta body input)as[out used| | |why]eqn:HC;
      try discriminate.
    inversion H;subst output.
    exact(ResourceSubstitutionDescent.ResourceSubstitutionDescent.contract_beta_decreases n body input out used HC).
  - destruct M as[r|D B|i|ann body|f u];try discriminate.
    destruct input as[t|h fields];[discriminate|].
    destruct h as[t|h a];[destruct t;try discriminate|discriminate].
    destruct fields as[t|df ds];[discriminate|].
    cbn[proof_step]in H.
    destruct(proof_step depth f df)as[out|]eqn:HF;[|discriminate].
    inversion H;subst output.
    pose proof(IH n f df out HF)as HD.
    cbn[rapp code_size];lia.
Qed.

(** The existing depth-indexed source operation selects exactly the next
    deterministic head redex. This bridge concerns the actual original term,
    including its annotations, and does not inspect a certificate. *)
Lemma head_step_source_step n(M:Term nat n) : forall N,
  RkEval.head_step M=Some N -> exists depth,source_step depth M=Some N.
Proof.
  induction M as[n r|n D IHD B IHB|n i|n ann IHann body IHbody|n f IHf u IHu];
    intros N H;try discriminate.
  destruct f as[r|D B|i|ann body|f v];try discriminate.
  - inversion H;subst N;exists 0;reflexivity.
  - change(option_map(fun g=>app g u)(RkEval.head_step(app f v))=Some N)in H.
    destruct(RkEval.head_step(app f v))as[g|]eqn:HF;[|discriminate].
    inversion H;subst N.
    destruct(IHf g eq_refl)as[depth HD].
    exists(S depth);cbn[source_step];now rewrite HD.
Qed.

(** The schedule is produced by the proof, not supplied as an input. Its run
    uses the actual computed certificate at every step. The final classifier
    is unchanged and the resource context changes only by permutation. *)
Theorem accepted_whnf_bound selected fuel :
  forall n(M:Term nat n)input K A,
  code_size input<=fuel -> infer selected M input=Some(K,A) ->
  exists N output H schedule,
    RkEval.whnf fuel M=RkEval.Finished N /\
    run schedule M input=Some(N,output) /\
    infer selected N output=Some(H,A) /\
    Permutation H K /\ length schedule<=fuel.
Proof.
  induction fuel as[|fuel IH];intros n M input K A HS HI;
    destruct(RkEval.head_step M)as[N|]eqn:HN.
  - destruct(head_step_source_step n M N HN)as[depth HD].
    destruct(step_preserves selected depth n M N input K A HD HI)
      as[mid[D[HM[HDI HP]]]].
    pose proof(proof_step_decreases depth n M input mid HM)as HL;lia.
  - exists M,input,K,[];split.
    + cbn[RkEval.whnf RkEval.run_steps];now rewrite HN.
    + split;[reflexivity|];split;[exact HI|];split.
      * apply Permutation_refl.
      * cbn[length];lia.
  - destruct(head_step_source_step n M N HN)as[depth HD].
    destruct(step_preserves selected depth n M N input K A HD HI)
      as[mid[D[HM[HDI HP]]]].
    pose proof(proof_step_decreases depth n M input mid HM)as HL.
    assert(HB:code_size mid<=fuel)by lia.
    destruct(IH n N mid D A HB HDI)
      as[P[output[H[schedule[HE[HR[HO[HK HLN]]]]]]]].
    exists P,output,H,(depth::schedule);split.
    + cbn[RkEval.whnf RkEval.run_steps];rewrite HN;exact HE.
    + split;[cbn[run];now rewrite HD,HM|].
      split;[exact HO|];split.
      * eapply Permutation_trans;[exact HK|exact HP].
      * cbn[length];lia.
  - exists M,input,K,[];split.
    + cbn[RkEval.whnf RkEval.run_steps];now rewrite HN.
    + split;[reflexivity|];split;[exact HI|];split.
      * apply Permutation_refl.
      * cbn[length];lia.
Qed.

Corollary accepted_whnf selected n(M:Term nat n)input K A :
  infer selected M input=Some(K,A) ->
  exists N output H schedule,
    RkEval.whnf(code_size input)M=RkEval.Finished N /\
    run schedule M input=Some(N,output) /\
    infer selected N output=Some(H,A) /\
    Permutation H K /\ length schedule<=code_size input.
Proof. intro H;apply accepted_whnf_bound;[lia|exact H]. Qed.

(** This isolates the exact remaining coverage gap: a resource-accepted probe
    cannot come from a closed ORIGINAL Bottom inhabitant. No assertion that
    every original typing derivation supplies such a certificate is assumed. *)
Corollary accepted_probe_refutes_bottom selected t input K A :
  infer selected (WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe t)
    input=Some(K,A) -> ~Core.Typed ε t CommonCodes.Bottom.
Proof.
  intro HI.
  destruct(accepted_whnf selected 1
    (WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe t)input K A HI)
    as[N[output[H[schedule[HE Hrest]]]]].
  apply WeakHeadBottomSeparation.WeakHeadBottomSeparation.finished_probe_refutes_bottom.
  exists(code_size input),N;exact HE.
Qed.

End ResourceHeadTermination.
Print Assumptions ResourceHeadTermination.proof_step_decreases.
Print Assumptions ResourceHeadTermination.head_step_source_step.
Print Assumptions ResourceHeadTermination.accepted_whnf_bound.
Print Assumptions ResourceHeadTermination.accepted_whnf.
Print Assumptions ResourceHeadTermination.accepted_probe_refutes_bottom.
