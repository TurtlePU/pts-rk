(** Existence in the dependent substitution naturality square.
    The new type computation is a weak readback, with an explicit code bound;
    no success premise for a reordered stage-indexed substitution is needed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationCertificates
  PositiveNormalizationReadback PositiveNormalizationSerialization NormalizationReadbackScripts
  NormalizationScriptWorkers NormalFormAlgebra StandardReadback ReadbackTransport.

Module NormalTypeSubstitutionReadback.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizationScriptWorkers.NormalizationScriptWorkers NormalFormAlgebra.NormalFormAlgebra
  StandardReadback.StandardReadback ReadbackTransport.ReadbackTransport.

Lemma readback_reduces n t u d : @readN n t d=Some u -> reduces_to nat n t u.
Proof.
  intro E; apply (RkEval.normalize_sound (expansions d));
    apply (readback_reduction_fuel _ _ _ _ _ E); constructor.
Qed.

Definition replaced_script r {k n} d (t : Term nat k) (sigma : Fin k -> Term nat n) :=
  script_value (snd (script_workers r) k n d t sigma (quote_environment sigma)).

Lemma replaced_readback r k n d (t T : Term nat k) (sigma : Fin k -> Term nat n) V :
  readN t d=Some T -> (forall i,normalb (sigma i)=true) -> replace_nf r T sigma=Some V ->
  readN (replace sigma t) (replaced_script r d t sigma)=Some V.
Proof.
  intros HT HS HV; exact (replacement_value _ _ _ _ _ _ _ _ _ _ HT (environment_quoted _ _ _ HS) HV).
Qed.

Lemma substitution_reduces n (B C : Term nat (S n)) u v :
  reduces_to nat (S n) B C -> reduces_to nat n u v ->
  reduces_to nat n (subst B u) (subst C v).
Proof.
  intros HB HU; eapply rtc_trans; [apply (replace_rtc (fin_match u (fun i=>var i))),HB | apply rtc_sub,HU].
Qed.

Theorem naturality_exists r q h k n (B : Term nat (S k)) (u C : Term nat k) d
  (sigma : Fin k -> Term nat n) C' B' u' :
  normalb B=true -> normalb u=true -> (forall i,normalb (sigma i)=true) ->
  readN (subst B u) d=Some C -> replace_nf r C sigma=Some C' ->
  replace_nf q B (transpose sigma)=Some B' -> replace_nf h u sigma=Some u' ->
  exists e, readN (subst B' u') e=Some C' /\
    expansions e<=expansions (replaced_script r d (subst B u) sigma) /\
    code_size (encodeN e)<=
      (8*nodes (subst B' u'))^(3^expansions (replaced_script r d (subst B u) sigma)).
Proof.
  intros HB HU HS EC EC' EB EU.
  pose proof (replaced_readback _ _ _ _ _ _ _ _ EC HS EC') as RC.
  pose proof (replacement_value q (S k) (S n) (quote B) B B
    (transpose sigma) (transpose sigma) (lift_scripts (quote_environment sigma)) B'
    (proj2 (quote_normal _ _ HB)) (lifted_reads _ _ _ _ _ (environment_quoted _ _ _ HS)) EB) as RB.
  pose proof (replacement_readback _ _ _ _ _ _ HU HS EU) as RU.
  apply (forward _ _ _ _ _ RC).
  rewrite replace_subst; apply substitution_reduces; eapply readback_reduces; eassumption.
Qed.

End NormalTypeSubstitutionReadback.
Print Assumptions NormalTypeSubstitutionReadback.naturality_exists.
