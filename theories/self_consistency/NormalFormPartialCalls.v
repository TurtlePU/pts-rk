(** A partial call may use results of earlier siblings. The reduction profile
    of its instantiated input comes from the original root and keeps the same
    node bound through beta contraction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction Congruence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NormalFormWorkerWork NormalFormWorkCarrier
  PositiveNormalizationReductionProfile.

Module NormalFormPartialCalls.
Import NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkCarrier.NormalFormWorkCarrier
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Theorem work_reduces :
  (forall r k n t sigma v w, ReplaceWork r k n t sigma v w ->
     reduces_to nat n (replace sigma t) v) /\
  (forall r n f u v w, ApplyWork r n f u v w ->
     reduces_to nat n (app f u) v).
Proof.
  apply work_ind.
  - intros; constructor.
  - intros; constructor.
  - intros; cbn [replace]; cong_par; auto; typeclasses eauto.
  - intros; cbn [replace]; cong_par; auto; typeclasses eauto.
  - intros r k n f u sigma x y v a b c HF RF HU RU HV RV.
    transitivity (app x y); [cbn [replace]; cong_par; auto; typeclasses eauto | exact RV].
  - intros; constructor.
  - intros r n A body u v w HW RW.
    econstructor; [apply step_beta | exact RW].
Qed.

Inductive call : Type :=
| Replace (r k n : nat) (t : Term nat k) (sigma : Fin k -> Term nat n)
| Apply (r n : nat) (f u : Term nat n).
Arguments Replace r {k n} t sigma.
Arguments Apply r {n} f u.

Definition input_profile H M c :=
  match c with
  | Replace _ t sigma => Profile (replace sigma t) H M
  | Apply _ f u => Profile (app f u) H M
  end.

Inductive binder := Product | Lambda.
Definition bind {n} (kind : binder) (A : Term nat n) (b : Term nat (S n)) :=
  match kind with Product => Π A b | Lambda => lam A b end.

Inductive calls : call -> call -> Prop :=
| domain r k n kind A b (sigma : Fin k -> Term nat n) :
    calls (Replace r (bind kind A b) sigma) (Replace r A sigma)
| body r k n kind A b (sigma : Fin k -> Term nat n) v w :
    ReplaceWork r k n A sigma v w ->
    calls (Replace r (bind kind A b) sigma) (Replace r b (transpose sigma))
| function r k n f u (sigma : Fin k -> Term nat n) :
    calls (Replace r (app f u) sigma) (Replace r f sigma)
| argument r k n f u (sigma : Fin k -> Term nat n) x w :
    ReplaceWork r k n f sigma x w ->
    calls (Replace r (app f u) sigma) (Replace r u sigma)
| apply_outputs r k n f u (sigma : Fin k -> Term nat n) x y a b :
    ReplaceWork r k n f sigma x a -> ReplaceWork r k n u sigma y b ->
    calls (Replace r (app f u) sigma) (Apply r x y)
| contract r n A (b : Term nat (S n)) u :
    calls (Apply (S r) (lam A b) u) (Replace r b (@push nat 0 n u)).

Lemma reduct_profile n (s t : Term nat n) H M :
  reduces_to nat n s t -> Profile s H M -> Profile t H M.
Proof.
  intros R HP. destruct (rtc_steps _ _ _ R) as [k HK].
  eapply profile_mono; [| reflexivity | exact (profile_reduct n k s t H M HP HK)]; lia.
Qed.

Ltac project_profile ctx :=
  eapply (profile_context _ _ ctx); [intros; constructor; assumption | intro; cbn [nodes]; lia | assumption].

Lemma child_profile c c' H M :
  calls c c' -> input_profile H M c -> input_profile H M c'.
Proof.
  intros edge; destruct edge; cbn [input_profile replace]; intro HP.
  - destruct kind; cbn [bind replace] in HP.
    + project_profile (fun x => Π x (replace (transpose sigma) b)).
    + project_profile (fun x => lam x (replace (transpose sigma) b)).
  - destruct kind; cbn [bind replace] in HP.
    + project_profile (fun x => Π (replace sigma A) x).
    + project_profile (lam (replace sigma A)).
  - project_profile (fun x => app x (replace sigma u)).
  - project_profile (app (replace sigma f)).
  - eapply reduct_profile; [| exact HP].
    cong_par; first [solve [eapply (proj1 work_reduces); eassumption] | typeclasses eauto].
  - eapply reduct_profile; [apply rtc_in, step_beta | exact HP].
Qed.

Theorem partial_profile c c' H M :
  RTC calls c c' -> input_profile H M c -> input_profile H M c'.
Proof.
  intros path; induction path; [auto | intro HP; apply IHpath; eapply child_profile; eassumption].
Qed.

Corollary partial_beta_body c r n A (b : Term nat (S n)) u H M :
  RTC calls c (Apply (S r) (lam A b) u) -> input_profile H M c ->
  nodes b <= M.
Proof.
  intros path HP. pose proof (partial_profile _ _ _ _ path HP) as HF.
  pose proof (profile_nodes _ _ _ _ HF) as HB. cbn [nodes] in HB; lia.
Qed.

(** The independent profile now supplies the body premise of bounded_work. *)
Theorem profiled_bodies :
 (forall r k n t sigma v w (tree : ReplaceWork r k n t sigma v w),
   forall H M, input_profile H M (Replace r t sigma) ->
   replacement_bodies M _ _ _ _ _ _ _ tree) /\
 (forall r n f u v w (tree : ApplyWork r n f u v w),
   forall H M, input_profile H M (Apply r f u) ->
   application_bodies M _ _ _ _ _ _ tree).
Proof.
  apply work_ind.
  - intros; constructor.
  - intros; constructor.
  - intros r k n A B sigma x y a b HA IHA HB IHB H M HP. constructor.
    + apply (IHA H M). exact (child_profile _ _ H M (domain r k n Product A B sigma) HP).
    + apply (IHB H M). exact (child_profile _ _ H M (body r k n Product A B sigma x a HA) HP).
  - intros r k n A B sigma x y a b HA IHA HB IHB H M HP. constructor.
    + apply (IHA H M). exact (child_profile _ _ H M (domain r k n Lambda A B sigma) HP).
    + apply (IHB H M). exact (child_profile _ _ H M (body r k n Lambda A B sigma x a HA) HP).
  - intros r k n f u sigma x y v a b c HF IHF HU IHU HV IHV H M HP. constructor.
    + apply (IHF H M). exact (child_profile _ _ H M (function r k n f u sigma) HP).
    + apply (IHU H M). exact (child_profile _ _ H M (argument r k n f u sigma x a HF) HP).
    + apply (IHV H M). exact (child_profile _ _ H M (apply_outputs r k n f u sigma x y a b HF HU) HP).
  - intros; constructor.
  - intros r n A b u v w HW IH H M HP. constructor.
    + exact (partial_beta_body _ r n A b u H M (rtc_refl _ _) HP).
    + apply (IH H M). exact (child_profile _ _ H M (contract r n A b u) HP).
Qed.

Corollary replacement_work_bound r k n t sigma v w H M :
  ReplaceWork r k n t sigma v w -> Profile (replace sigma t) H M ->
  w <= 4 ^ replacement_phase M r k t.
Proof.
  intros tree HP. apply (proj1 (bounded_work M) _ _ _ _ _ _ _ tree).
  exact (proj1 profiled_bodies _ _ _ _ _ _ _ tree H M HP).
Qed.
(** Rank exhaustion is the only failure of the original evaluator. The
    path to exhaustion records successful earlier siblings only. *)
Definition succeeds (c : call) : Prop :=
  match c with
  | Replace r t sigma => exists v w, ReplaceWork r _ _ t sigma v w
  | Apply r f u => exists v w, ApplyWork r _ f u v w
  end.

Definition exhausted (c : call) : Prop :=
  exists n A (b : Term nat (S n)) u, RTC calls c (Apply 0 (lam A b) u).
Definition outcome c := succeeds c \/ exhausted c.

Lemma earlier_exhaustion c d : calls c d -> exhausted d -> exhausted c.
Proof.
  intros edge [n [A [b [u path]]]].
  exists n,A,b,u. econstructor; eassumption.
Qed.

Lemma binder_outcome r k n kind A b (sigma : Fin k -> Term nat n) :
  outcome (Replace r A sigma) -> outcome (Replace r b (transpose sigma)) ->
  outcome (Replace r (bind kind A b) sigma).
Proof.
  intros [[x [a HA]]|failure] second.
  - destruct second as [[y [c HB]]|failure].
    + left. exists (bind kind x y),(S (a+c)). destruct kind; constructor; assumption.
    + right. exact (earlier_exhaustion _ _ (body r k n kind A b sigma x a HA) failure).
  - right. exact (earlier_exhaustion _ _ (domain r k n kind A b sigma) failure).
Qed.

Lemma replace_outcome r (applications : forall n (f u : Term nat n), outcome (Apply r f u)) :
  forall k (t : Term nat k) n (sigma : Fin k -> Term nat n), outcome (Replace r t sigma).
Proof.
  intros k t; induction t; intros m sigma.
  - left; do 2 eexists; constructor.
  - apply (binder_outcome r _ _ Product); auto.
  - left; do 2 eexists; constructor.
  - apply (binder_outcome r _ _ Lambda); auto.
  - destruct (IHt1 m sigma) as [[x [a HF]]|failure].
    + destruct (IHt2 m sigma) as [[y [b HU]]|failure].
      * destruct (applications m x y) as [[v [c HV]]|failure].
        -- left; exists v,(S (a+b+c)); eapply replace_application; eassumption.
        -- right. exact (earlier_exhaustion _ _
               (apply_outputs r _ _ t1 t2 sigma x y a b HF HU) failure).
      * right. exact (earlier_exhaustion _ _ (argument r _ _ t1 t2 sigma x a HF) failure).
    + right. exact (earlier_exhaustion _ _ (function r _ _ t1 t2 sigma) failure).
Qed.

Theorem apply_outcome : forall r n (f u : Term nat n), outcome (Apply r f u).
Proof.
  induction r as [|r IH]; intros n f u; destruct f;
    try solve [left; eexists; exists 1; apply apply_neutral; reflexivity].
  - right; do 4 eexists; apply rtc_refl.
  - destruct (replace_outcome r IH _ f2 n (@push nat 0 n u)) as [[v [w HW]]|failure].
    + left; exists v,(S w); constructor; exact HW.
    + right. exact (earlier_exhaustion _ _ (contract r n f1 f2 u) failure).
Qed.

Theorem success_without_exhaustion c : ~ exhausted c -> succeeds c.
Proof.
  intros safe. assert (result : outcome c).
  { destruct c as [r k n t sigma |r n f u].
    - exact (replace_outcome r (apply_outcome r) k t n sigma).
    - exact (apply_outcome r n f u). }
  destruct result as [success|failure]; [exact success|contradiction].
Qed.

End NormalFormPartialCalls.

Print Assumptions NormalFormPartialCalls.work_reduces.
Print Assumptions NormalFormPartialCalls.partial_profile.
Print Assumptions NormalFormPartialCalls.partial_beta_body.
Print Assumptions NormalFormPartialCalls.profiled_bodies.
Print Assumptions NormalFormPartialCalls.replacement_work_bound.
Print Assumptions NormalFormPartialCalls.success_without_exhaustion.
