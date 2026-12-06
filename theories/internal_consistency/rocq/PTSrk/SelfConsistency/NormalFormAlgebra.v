(** Successful normal-form computations have an algebra independent of their
    stage allowance. All witnesses below are explicit readback scripts; no
    confluence, source typing, strong-normalization admission or Choice is used. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts NormalizationScriptWorkers.

Module NormalFormAlgebra.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizationScriptWorkers.NormalizationScriptWorkers.

Definition replace_nf r {k n} (t : Term nat k) (sigma : Fin k -> Term nat n) :=
  replace_form (fst (form_workers r)) t sigma.
Definition apply_nf r : FormApp := fst (form_workers r).
Definition subst_nf r : FormSub := snd (form_workers r).
Lemma subst_nf_replace r m n (t : Term nat (S m+n)) u :
  subst_nf r m n t u=replace_nf r t (@push nat m n u).
Proof. unfold subst_nf; rewrite form_substitution; reflexivity. Qed.

Definition quote_environment {k n} (sigma : Fin k -> Term nat n) :=
  fun i=>quote (sigma i).
Lemma environment_quoted k n (sigma : Fin k -> Term nat n) :
  (forall i,normalb (sigma i)=true) -> EnvironmentReads sigma sigma (quote_environment sigma).
Proof. intros H i; exact (proj2 (quote_normal _ _ (H i))). Qed.

Definition replacement_script r {k n} (t : Term nat k) (sigma : Fin k -> Term nat n) :=
  script_value (snd (script_workers r) k n (quote t) t sigma (quote_environment sigma)).
Definition application_script r n (f u : Term nat n) :=
  script_value (fst (script_workers r) n (quote f) f u (quote u)).

Theorem replacement_readback r k n (t : Term nat k) (sigma : Fin k -> Term nat n) v :
  normalb t=true -> (forall i,normalb (sigma i)=true) -> replace_nf r t sigma=Some v ->
  readN (replace sigma t) (replacement_script r t sigma)=Some v.
Proof.
  intros HT HS HV; apply (replacement_value r k n (quote t) t t sigma sigma
    (quote_environment sigma) v); [apply quote_normal; exact HT|apply environment_quoted; exact HS|exact HV].
Qed.

Theorem application_readback r n (f u v : Term nat n) :
  normalb f=true -> normalb u=true -> apply_nf r n f u=Some v ->
  readN (app f u) (application_script r n f u)=Some v.
Proof.
  intros HF HU HV; apply (application_value r n (quote f) f u f u v (quote u));
    [apply quote_normal; exact HF|apply quote_normal; exact HU|exact HV].
Qed.

Corollary replacement_normal r k n (t : Term nat k) (sigma : Fin k -> Term nat n) v :
  normalb t=true -> (forall i,normalb (sigma i)=true) -> replace_nf r t sigma=Some v ->
  normalb v=true.
Proof.
  intros HT HS HV; exact (proj1 (proj1 readback_formed _ _ _ _
    (replacement_readback _ _ _ _ _ _ HT HS HV))).
Qed.
Corollary application_normal r n (f u v : Term nat n) :
  normalb f=true -> normalb u=true -> apply_nf r n f u=Some v -> normalb v=true.
Proof.
  intros HF HU HV; exact (proj1 (proj1 readback_formed _ _ _ _
    (application_readback _ _ _ _ _ HF HU HV))).
Qed.

Theorem replacement_stage_coherent r s k n (t : Term nat k)
  (sigma : Fin k -> Term nat n) u v :
  normalb t=true -> (forall i,normalb (sigma i)=true) ->
  replace_nf r t sigma=Some u -> replace_nf s t sigma=Some v -> u=v.
Proof.
  intros HT HS HU HV; eapply (proj1 script_unique);
    [exact (replacement_readback _ _ _ _ _ _ HT HS HU)|
     exact (replacement_readback _ _ _ _ _ _ HT HS HV)].
Qed.
Theorem application_stage_coherent r s n (f u v w : Term nat n) :
  normalb f=true -> normalb u=true ->
  apply_nf r n f u=Some v -> apply_nf s n f u=Some w -> v=w.
Proof.
  intros HF HU HV HW; eapply (proj1 script_unique);
    [exact (application_readback _ _ _ _ _ HF HU HV)|
     exact (application_readback _ _ _ _ _ HF HU HW)].
Qed.

(** The premise requires the displayed computations to succeed. It does not
    infer success of a different order, which could inspect erased fields. *)
Theorem replacement_composition r s q h k m n (t : Term nat k)
  (sigma : Fin k -> Term nat m) (tau : Fin m -> Term nat n)
  (composite : Fin k -> Term nat n) a b c :
  normalb t=true -> (forall i,normalb (sigma i)=true) -> (forall i,normalb (tau i)=true) ->
  replace_nf r t sigma=Some a -> replace_nf s a tau=Some b ->
  (forall i,replace_nf q (sigma i) tau=Some (composite i)) ->
  replace_nf h t composite=Some c -> b=c.
Proof.
  intros HT HS HU EA EB EC ED.
  pose proof (replacement_readback _ _ _ _ _ _ HT HS EA) as RA.
  pose proof (replacement_value s m n (replacement_script r t sigma)
    (replace sigma t) a tau tau (quote_environment tau) b RA
    (environment_quoted _ _ _ HU) EB) as RB.
  assert (HE : EnvironmentReads (fun i=>replace tau (sigma i)) composite
    (fun i=>replacement_script q (sigma i) tau)).
  { intro i; exact (replacement_readback _ _ _ _ _ _ (HS i) HU (EC i)). }
  pose proof (replacement_value h k n (quote t) t t
    (fun i=>replace tau (sigma i)) composite
    (fun i=>replacement_script q (sigma i) tau) c
    (proj2 (quote_normal _ _ HT)) HE ED) as RC.
  rewrite <- replace_replace in RC.
  eapply (proj1 script_unique); [exact RB|exact RC].
Qed.

Theorem replacement_application r s q h j k n (f u : Term nat k)
  (sigma : Fin k -> Term nat n) v v' f' u' w :
  normalb f=true -> normalb u=true -> (forall i,normalb (sigma i)=true) ->
  apply_nf r k f u=Some v -> replace_nf s v sigma=Some v' ->
  replace_nf q f sigma=Some f' -> replace_nf h u sigma=Some u' ->
  apply_nf j n f' u'=Some w -> v'=w.
Proof.
  intros HF HU HS EV EV' EF EU EW.
  pose proof (application_readback _ _ _ _ _ HF HU EV) as RV.
  pose proof (replacement_value s k n (application_script r k f u)
    (app f u) v sigma sigma (quote_environment sigma) v' RV
    (environment_quoted _ _ _ HS) EV') as RV'.
  pose proof (replacement_readback _ _ _ _ _ _ HF HS EF) as RF.
  pose proof (replacement_readback _ _ _ _ _ _ HU HS EU) as RU.
  pose proof (application_value j n (replacement_script q f sigma)
    (replace sigma f) (replace sigma u) f' u' w (replacement_script h u sigma)
    RF RU EW) as RW.
  eapply (proj1 script_unique); [exact RV'|exact RW].
Qed.

Theorem substitution_naturality r s q h j k n (B : Term nat (S k)) (u : Term nat k)
  (sigma : Fin k -> Term nat n) C C' B' u' D :
  normalb B=true -> normalb u=true -> (forall i,normalb (sigma i)=true) ->
  subst_nf r 0 k B u=Some C -> replace_nf s C sigma=Some C' ->
  replace_nf q B (transpose sigma)=Some B' -> replace_nf h u sigma=Some u' ->
  subst_nf j 0 n B' u'=Some D -> C'=D.
Proof.
  intros HB HU HS EC EC' EB EU ED.
  rewrite subst_nf_replace in EC,ED.
  pose proof (single_reads 0 k u u (quote u) (proj2 (quote_normal _ _ HU))) as HEU.
  pose proof (replacement_value r (S k) k (quote B) B B (@push nat 0 k u) (@push nat 0 k u)
    (single_scripts 0 k (quote u)) C (proj2 (quote_normal _ _ HB)) HEU EC) as RC.
  set (dC := script_value (snd (script_workers r) (S k) k (quote B) B (@push nat 0 k u)
    (single_scripts 0 k (quote u)))) in *.
  pose proof (replacement_value s k n dC (subst B u) C sigma sigma
    (quote_environment sigma) C' RC (environment_quoted _ _ _ HS) EC') as RC'.
  pose proof (replacement_value q (S k) (S n) (quote B) B B
    (transpose sigma) (transpose sigma) (lift_scripts (quote_environment sigma)) B'
    (proj2 (quote_normal _ _ HB)) (lifted_reads _ _ _ _ _ (environment_quoted _ _ _ HS)) EB) as RB.
  set (dB := script_value (snd (script_workers q) (S k) (S n) (quote B) B
    (transpose sigma) (lift_scripts (quote_environment sigma)))) in *.
  pose proof (replacement_readback _ _ _ _ _ _ HU HS EU) as RU.
  pose proof (replacement_value j (S n) n dB (replace (transpose sigma) B) B'
    (@push nat 0 n (replace sigma u)) (@push nat 0 n u')
    (single_scripts 0 n (replacement_script h u sigma)) D RB
    (single_reads 0 n _ _ _ RU) ED) as RD.
  change (replace (@push nat 0 n (replace sigma u)) (replace (transpose sigma) B))
    with (subst (replace (transpose sigma) B) (replace sigma u)) in RD.
  rewrite <- replace_subst in RD.
  eapply (proj1 script_unique); [exact RC'|exact RD].
Qed.

End NormalFormAlgebra.
Print Assumptions NormalFormAlgebra.replacement_readback.
Print Assumptions NormalFormAlgebra.application_readback.
Print Assumptions NormalFormAlgebra.replacement_normal.
Print Assumptions NormalFormAlgebra.application_normal.
Print Assumptions NormalFormAlgebra.replacement_stage_coherent.
Print Assumptions NormalFormAlgebra.application_stage_coherent.
Print Assumptions NormalFormAlgebra.replacement_composition.
Print Assumptions NormalFormAlgebra.replacement_application.
Print Assumptions NormalFormAlgebra.substitution_naturality.
