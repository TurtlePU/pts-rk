(** Standardize an additional ORIGINAL beta step, retaining a count bound.
    The input step is the existing seven-constructor annotated StepCode. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StandardReduction NativeProofCodes.

Module StandardReductionSteps.
Import StandardReduction.StandardReduction NativeProofCodes.NativeProofCodes.

Lemma head_step_application n (f g u : Term nat n) :
  RkEval.head_step f=Some g -> RkEval.head_step (app f u)=Some (app g u).
Proof. destruct f; try discriminate; cbn [RkEval.head_step]; intro E; now rewrite E. Qed.

Fixpoint head_application {n f g} (h : @Head n f g) u : Head (app f u) (app g u).
Proof.
  destruct h; [constructor | econstructor; [eapply head_step_application; eassumption | exact (@head_application _ _ _ h u)]].
Defined.

Lemma head_application_count n f g (h : @Head n f g) u :
  head_count (head_application h u)=head_count h.
Proof.
  induction h; [reflexivity |].
  change (S (head_count (head_application h u))=S (head_count h)); now rewrite IHh.
Qed.

Definition substitution_environment {n u v} (p : @Std n u v) :
  forall i, Std (fin_match u (fun i=>var i) i) (fin_match v (fun i=>var i) i).
Proof.
  intro i; dependent elimination i as [fzero | fsucc i]; cbn [fin_match];
    [exact p | exact (identity (var i))].
Defined.

Lemma substitution_environment_count n u v (p : @Std n u v) i :
  count (substitution_environment p i)<=count p.
Proof.
  dependent elimination i as [fzero | fsucc i].
  - change (count p<=count p); reflexivity.
  - change (0<=count p); lia.
Qed.

Definition substituted {n b c u v} (p : @Std (S n) b c) (q : @Std n u v) :
  Std (subst b u) (subst c v) :=
  replaced p n (fin_match u (fun i=>var i)) (fin_match v (fun i=>var i))
    (substitution_environment q).

Lemma substituted_count n b c u v (p : @Std (S n) b c) (q : @Std n u v) :
  count (substituted p q)<=count p+nodes c*count q.
Proof. apply replaced_count,substitution_environment_count. Qed.

Definition beta_ready {n t f u A b c v}
  (h : @Head n t (app f u)) (hf : Head f (lam A b))
  (pb : Std b c) (pu : Std u v) : Std t (subst c v) :=
  prepend h (prepend (head_application hf u)
    (prepend (head_cons (app (lam A b) u) _ _ eq_refl (head_refl (subst b u)))
      (substituted pb pu))).

Lemma beta_ready_count n t f u A b c v
  (h : @Head n t (app f u)) (hf : Head f (lam A b))
  (pb : Std b c) (pu : Std u v) :
  count (beta_ready h hf pb pu)<=head_count h+head_count hf+1+count pb+nodes c*count pu.
Proof.
  unfold beta_ready; repeat rewrite prepend_count; rewrite head_application_count.
  cbn [head_count]; pose proof (substituted_count _ _ _ _ _ pb pu); lia.
Qed.

Definition contract n t A b u (p : @Std n t (app (lam A b) u)) :
  {q : Std t (subst b u) | count q<=1+nodes b*count p}.
Proof.
  dependent elimination p.
  match goal with q : Std _ (lam _ _) |- _ => dependent elimination q end.
  match goal with
  | h : Head ?t (app ?f ?u), hf : Head ?f (lam ?A ?b),
    pb : Std ?b ?c, pu : Std ?u ?v |- _ =>
      refine (exist _ (beta_ready h hf pb pu) _);
      pose proof (beta_ready_count _ _ _ _ _ _ _ _ h hf pb pu);
      pose proof (nodes_positive c)
  end.
  cbn [count]; nia.
Defined.

Definition after_step n (s : StepCode n) : forall t (p : Std t (step_source s)),
  {q : Std t (step_target s) | count q<=1+nodes (step_source s)*count p}.
Proof.
  induction s as [n A b u|n s IH B|n A s IH|n s IH b|n A s IH|n s IH u|n f s IH];
    intros start p; cbn [step_source step_target] in *.
  - destruct (contract _ _ _ _ _ p) as [q HQ].
    exists q; cbn [nodes]; nia.
  - dependent elimination p as [std_pi start A0 B0 C0 D0 h p1 p2]; destruct (IH _ p1) as [q HQ].
    exists (std_pi _ _ _ _ _ h q p2); cbn [count nodes] in *; nia.
  - dependent elimination p as [std_pi start A0 B0 C0 D0 h p1 p2]; destruct (IH _ p2) as [q HQ].
    exists (std_pi _ _ _ _ _ h p1 q); cbn [count nodes] in *; nia.
  - dependent elimination p as [std_lam start A0 b0 C0 d0 h p1 p2]; destruct (IH _ p1) as [q HQ].
    exists (std_lam _ _ _ _ _ h q p2); cbn [count nodes] in *; nia.
  - dependent elimination p as [std_lam start A0 b0 C0 d0 h p1 p2]; destruct (IH _ p2) as [q HQ].
    exists (std_lam _ _ _ _ _ h p1 q); cbn [count nodes] in *; nia.
  - dependent elimination p as [std_app start f0 u0 g0 v0 h p1 p2]; destruct (IH _ p1) as [q HQ].
    exists (std_app _ _ _ _ _ h q p2); cbn [count nodes] in *; nia.
  - dependent elimination p as [std_app start f0 u0 g0 v0 h p1 p2]; destruct (IH _ p2) as [q HQ].
    exists (std_app _ _ _ _ _ h p1 q); cbn [count nodes] in *; nia.
Defined.

End StandardReductionSteps.
Print Assumptions StandardReductionSteps.after_step.
