(** Explicit successful normal-form worker trees. The work index counts
    replacement/application calls, not generated readback certificates.
    It contains no checking, typing, normalization or output-size premise. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadbackWorkers
  NormalizationScriptWorkers.
Module NormalFormWorkerWork.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers.

Inductive ReplaceWork : nat -> forall k n,
    Term nat k -> (Fin k -> Term nat n) -> Term nat n -> nat -> Prop :=
| replace_sort : forall r k n i (sigma : Fin k -> Term nat n),
    ReplaceWork r k n (𝓤 i) sigma (𝓤 i) 1
| replace_variable : forall r k n (i : Fin k) (sigma : Fin k -> Term nat n),
    ReplaceWork r k n (var i) sigma (sigma i) 1
| replace_product : forall r k n (A : Term nat k) (B : Term nat (S k))
    (sigma : Fin k -> Term nat n) x y a b,
    ReplaceWork r k n A sigma x a ->
    ReplaceWork r (S k) (S n) B (transpose sigma) y b ->
    ReplaceWork r k n (Π A B) sigma (Π x y) (S (a+b))
| replace_lambda : forall r k n (A : Term nat k) (B : Term nat (S k))
    (sigma : Fin k -> Term nat n) x y a b,
    ReplaceWork r k n A sigma x a ->
    ReplaceWork r (S k) (S n) B (transpose sigma) y b ->
    ReplaceWork r k n (lam A B) sigma (lam x y) (S (a+b))
| replace_application : forall r k n (f u : Term nat k)
    (sigma : Fin k -> Term nat n) x y v a b c,
    ReplaceWork r k n f sigma x a ->
    ReplaceWork r k n u sigma y b ->
    ApplyWork r n x y v c ->
    ReplaceWork r k n (app f u) sigma v (S (a+b+c))
with ApplyWork : nat -> forall n,
    Term nat n -> Term nat n -> Term nat n -> nat -> Prop :=
| apply_neutral : forall r n (f u : Term nat n),
    isLambda f=false -> ApplyWork r n f u (app f u) 1
| apply_beta : forall r n (A : Term nat n) (b : Term nat (S n)) u v w,
    ReplaceWork r (S n) n b (@push nat 0 n u) v w ->
    ApplyWork (S r) n (lam A b) u v (S w).

Scheme replace_work_ind := Induction for ReplaceWork Sort Prop
with apply_work_ind := Induction for ApplyWork Sort Prop.
Combined Scheme work_ind from replace_work_ind, apply_work_ind.

Theorem work_positive :
 (forall r k n t sigma v w, ReplaceWork r k n t sigma v w -> 1<=w) /\
 (forall r n f u v w, ApplyWork r n f u v w -> 1<=w).
Proof. apply work_ind;intros;lia. Qed.

Theorem work_sound :
 (forall r k n t sigma v w, ReplaceWork r k n t sigma v w ->
   replace_form (fst (form_workers r)) t sigma=Some v) /\
 (forall r n f u v w, ApplyWork r n f u v w ->
   fst (form_workers r) n f u=Some v).
Proof.
 apply work_ind.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros r k n A B sigma x y a b HA EA HB EB.
   cbn [replace_form];now rewrite EA,EB.
 - intros r k n A B sigma x y a b HA EA HB EB.
   cbn [replace_form];now rewrite EA,EB.
 - intros r k n f u sigma x y v a b c HF EF HU EU HV EV.
   cbn [replace_form];now rewrite EF,EU.
 - intros r n f u HF;destruct r.
   + exact (base_neutral n f u HF).
   + exact (app_neutral _ n f u HF).
 - intros r n A b u v w HB EB.
   change (snd (form_workers r) 0 n b u=Some v).
   rewrite NormalizationScriptWorkers.form_substitution.
   exact EB.
Qed.

Theorem replacement_coverage r ap :
 (forall n (f u v : Term nat n),ap n f u=Some v ->
    exists w,ApplyWork r n f u v w) ->
 forall k (t : Term nat k) n (sigma : Fin k -> Term nat n) v,
 replace_form ap t sigma=Some v -> exists w,ReplaceWork r k n t sigma v w.
Proof.
 intros HAP k t;induction t;intros m sigma v H;cbn [replace_form] in H.
 - inversion H;subst;exists 1;constructor.
 - destruct (replace_form ap t1 sigma) as [x|] eqn:EA;try discriminate.
   destruct (replace_form ap t2 (transpose sigma)) as [y|] eqn:EB;try discriminate.
   inversion H;subst v.
   destruct (IHt1 _ _ _ EA) as [a HA],(IHt2 _ _ _ EB) as [b HB].
   exists (S (a+b));now apply replace_product.
 - inversion H;subst;exists 1;constructor.
 - destruct (replace_form ap t1 sigma) as [x|] eqn:EA;try discriminate.
   destruct (replace_form ap t2 (transpose sigma)) as [y|] eqn:EB;try discriminate.
   inversion H;subst v.
   destruct (IHt1 _ _ _ EA) as [a HA],(IHt2 _ _ _ EB) as [b HB].
   exists (S (a+b));now apply replace_lambda.
 - destruct (replace_form ap t1 sigma) as [x|] eqn:EF;try discriminate.
   destruct (replace_form ap t2 sigma) as [y|] eqn:EU;try discriminate.
   destruct (IHt1 _ _ _ EF) as [a HA],(IHt2 _ _ _ EU) as [b HB].
   destruct (HAP _ _ _ _ H) as [c HC].
   exists (S (a+b+c));eapply replace_application;eassumption.
Qed.

Theorem workers_coverage r :
 (forall n (f u v : Term nat n),fst (form_workers r) n f u=Some v ->
    exists w,ApplyWork r n f u v w) /\
 (forall k (t : Term nat k) n (sigma : Fin k -> Term nat n) v,
    replace_form (fst (form_workers r)) t sigma=Some v ->
    exists w,ReplaceWork r k n t sigma v w).
Proof.
 induction r as [|r [HA HR]].
 - assert (HAP:forall n (f u v:Term nat n),fst (form_workers 0) n f u=Some v ->
     exists w,ApplyWork 0 n f u v w).
   { intros n f u v H;destruct f;try discriminate;inversion H;subst v;
       exists 1;apply apply_neutral;reflexivity. }
   split;[exact HAP|apply replacement_coverage;exact HAP].
 - assert (HAP:forall n (f u v:Term nat n),fst (form_workers (S r)) n f u=Some v ->
     exists w,ApplyWork (S r) n f u v w).
   { intros n f u v H;destruct f;
       try solve [inversion H;subst v;exists 1;apply apply_neutral;reflexivity].
     change (snd (form_workers r) 0 n f2 u=Some v) in H.
     rewrite NormalizationScriptWorkers.form_substitution in H.
     destruct (HR _ _ _ _ _ H) as [w HW];exists (S w);now apply apply_beta. }
   split;[exact HAP|apply replacement_coverage;exact HAP].
Qed.

End NormalFormWorkerWork.
