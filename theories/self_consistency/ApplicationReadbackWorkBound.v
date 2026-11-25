(** Application size follows the actual lower-rank replacement calls and
    retains every expansion descriptor in the original script worker. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
 PositiveNormalizationReadback PositiveNormalizationStratified
 PositiveNormalizationReadbackWorkers PositiveNormalizationSubstitutionBounds
 PositiveNormalizationCertificateGrowth NormalizationScriptWorkers
 NormalFormWorkerWork NormalFormWorkViews ReadbackWorkArithmetic
 ReplacementReadbackWorkBound.
Module ApplicationReadbackWorkBound.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationReadback.PositiveNormalizationReadback
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationCertificateGrowth.PositiveNormalizationCertificateGrowth
 NormalizationScriptWorkers.NormalizationScriptWorkers
 NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkViews.NormalFormWorkViews
 ReadbackWorkArithmetic.ReadbackWorkArithmetic
 ReplacementReadbackWorkBound.ReplacementReadbackWorkBound.

Definition BetaBound r (sb:SubWorker):=
 forall q, r=S q -> forall n d (t T:Term nat (S n)) (u U:Term nat n) du V w out,
 readN t d=Some T -> readN u du=Some U ->
 ReplaceWork q (S n) n T (@push nat 0 n U) V w -> sb 0 n d t u du=Some out ->
 normal_size out<=bound w (normal_size d) (normal_size du).

Theorem application_bound r sb : BetaBound r sb -> ApplicationBound r (app_worker sb).
Proof.
 intros HS n d;revert n;induction d as [a|da IHA db IHB|e d IH];
 intros n f u F U V du w out HF HU HW HO.
 - inversion HO;subst out.
   change (5+atomic_size a+normal_size du<=bound w (2+atomic_size a) (normal_size du)).
   apply leaf_bound;unfold base;lia.
 - destruct f;try discriminate;cbn [readN] in HF.
   destruct (readN f1 da) as [A|] eqn:EA;try discriminate.
   destruct (readN f2 db) as [B|] eqn:EB;try discriminate;inversion HF;subst F.
   destruct (beta_view _ _ _ _ _ _ _ HW) as [q [h [ER [EW WB]]]];subst w.
   cbn [app_worker app_with] in HO.
   destruct (sb 0 n db f2 u du) as [b'|] eqn:OB;try discriminate;inversion HO;subst out.
   pose proof (HS _ ER _ _ _ _ _ _ _ _ _ _ EB HU WB OB) as HB.
   change (6+normal_size da+normal_size du+normal_size b'<=
     bound (S h) (3+normal_size da+normal_size db) (normal_size du)).
   apply beta_bound;[unfold base;lia|].
   eapply Nat.le_trans;[exact HB|];apply bound_monotone;lia.
 - cbn [readN] in HF;destruct (witness_target f e) as [g|] eqn:EG;try discriminate.
   cbn [app_worker app_with] in HO;rewrite EG in HO.
   destruct (app_with sb d g u du) as [d'|] eqn:OD;try discriminate;inversion HO;subst out.
   pose proof (IH _ _ _ _ _ _ _ _ _ HF HU HW OD) as HD.
   change (5+step_size e+normal_size d'<=
     bound w (3+step_size e+normal_size d) (normal_size du)).
   eapply Nat.le_trans with (m:=bound w (normal_size d) (normal_size du)+(5+step_size e));[lia|].
   apply bound_gap;lia.
Qed.

Lemma single_bound m n du : ScriptsBound (single_scripts m n du) (normal_size du).
Proof.
 intro i;unfold single_scripts;destruct (cut_variable m n i);
 [apply normal_size_minimum|lia].
Qed.

Theorem workers_bound r :
 ApplicationBound r (fst (script_workers r)) /\
 ReplacementBound r (snd (script_workers r)).
Proof.
 induction r as [|r [HA HR]].
 - assert (HA:ApplicationBound 0 (app_worker reject_sub)).
   { apply application_bound;intros q EQ;discriminate. }
   split;[exact HA|].
   intros k n d;exact (proj1 (replacement_bound 0 _ (proj1 (workers_related 0)) HA) d k n).
 - assert (HB:BetaBound (S r) (specialize_replace (snd (script_workers r)))).
   { intros q EQ n d t T u U du V w out HT HU HW HO;inversion EQ;subst q.
     exact (HR (S n) n d t T (@push nat 0 n u) (@push nat 0 n U)
       (single_scripts 0 n du) V w (normal_size du) out HT
       (single_reads 0 n u U du HU) (normal_size_minimum du)
       (single_bound 0 n du) HW HO). }
   pose proof (application_bound _ _ HB) as HAP.
   split;[exact HAP|].
   intros k n d;exact (proj1 (replacement_bound (S r) _ (proj1 (workers_related (S r))) HAP) d k n).
Qed.
End ApplicationReadbackWorkBound.
