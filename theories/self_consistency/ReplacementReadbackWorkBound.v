(** Size of the literal simultaneous-replacement scripts, measured by the
    independent normal-form call tree. No bound on a returned script is a
    premise. The callback obligation is discharged by rank induction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
 PositiveNormalizationReadback PositiveNormalizationStratified
 PositiveNormalizationReadbackWorkers PositiveNormalizationSubstitutionBounds
 NormalizationScriptWorkers NormalFormWorkerWork NormalFormWorkViews
 ReadbackWorkArithmetic.
Module ReplacementReadbackWorkBound.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationReadback.PositiveNormalizationReadback
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 NormalizationScriptWorkers.NormalizationScriptWorkers
 NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkViews.NormalFormWorkViews
 ReadbackWorkArithmetic.ReadbackWorkArithmetic.

Definition ScriptsBound {k} (ds:Fin k->NCert) b:=forall i,normal_size (ds i)<=b.
Definition ApplicationBound r (ap:AppWorker):=
 forall n d (f u F U V:Term nat n) du w out,
 readN f d=Some F -> readN u du=Some U -> ApplyWork r n F U V w ->
 ap n d f u du=Some out -> normal_size out<=bound w (normal_size d) (normal_size du).
Definition ReplacementBound r (rp:ReplaceWorker):=
 forall k n d (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w b out,
 readN t d=Some T -> EnvironmentReads sigma tau ds -> 3<=b -> ScriptsBound ds b ->
 ReplaceWork r k n T tau V w -> rp k n d t sigma ds=Some out ->
 normal_size out<=bound w (normal_size d) b.

Lemma lifted_bound k (ds:Fin k->NCert) b :
 3<=b -> ScriptsBound ds b -> ScriptsBound (lift_scripts ds) b.
Proof.
 intros HB HD i;dependent elimination i as [fzero|fsucc i];[exact HB|apply HD].
Qed.

Lemma normal_result r ap
 (HA:AppRelated ap (fst (form_workers r))) d k n
 (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w out :
 readN t d=Some T -> EnvironmentReads sigma tau ds ->
 ReplaceWork r k n T tau V w -> replaceN_script ap d t sigma ds=Some out ->
 readN (replace sigma t) out=Some V.
Proof.
 intros HT HE HW HO.
 pose proof (proj1 (replacement_with_related _ _ HA) d k n t T sigma tau ds HT HE) as H.
 rewrite HO,(proj1 work_sound _ _ _ _ _ _ _ HW) in H;exact H.
Qed.
Lemma atomic_result r ap
 (HA:AppRelated ap (fst (form_workers r))) d k n
 (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w out :
 readA t d=Some T -> EnvironmentReads sigma tau ds ->
 ReplaceWork r k n T tau V w -> replaceA_script ap d t sigma ds=Some out ->
 readN (replace sigma t) out=Some V.
Proof.
 intros HT HE HW HO.
 pose proof (proj1 (proj2 (replacement_with_related _ _ HA)) d k n t T sigma tau ds HT HE) as H.
 rewrite HO,(proj1 work_sound _ _ _ _ _ _ _ HW) in H;exact H.
Qed.

Theorem replacement_bound r ap :
 AppRelated ap (fst (form_workers r)) -> ApplicationBound r ap ->
 (forall d k n (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w b out,
 readN t d=Some T -> EnvironmentReads sigma tau ds -> 3<=b -> ScriptsBound ds b ->
 ReplaceWork r k n T tau V w -> replaceN_script ap d t sigma ds=Some out ->
 normal_size out<=bound w (normal_size d) b) /\
 (forall d k n (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w b out,
 readA t d=Some T -> EnvironmentReads sigma tau ds -> 3<=b -> ScriptsBound ds b ->
 ReplaceWork r k n T tau V w -> replaceA_script ap d t sigma ds=Some out ->
 normal_size out<=bound w (atomic_size d) b) /\
 (forall w:WCert,True).
Proof.
 intros HA HAP;apply certificates_induction.
 - intros a IH k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   eapply Nat.le_trans;[exact (IH _ _ _ _ _ _ _ _ _ _ _ HT HE HB HD HW HO)|].
   apply bound_monotone;[change (atomic_size a<=2+atomic_size a);lia|lia].
 - intros da IHA db IHB k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   destruct t;try discriminate;cbn [readN] in HT.
   destruct (readN t1 da) as [A|] eqn:EA;try discriminate.
   destruct (readN t2 db) as [B|] eqn:EB;try discriminate;inversion HT;subst T.
   destruct (lambda_view _ _ _ _ _ _ _ _ HW) as [x [y [a [c [EV [EW [WA WB]]]]]]];subst V w.
   cbn [replaceN_script] in HO.
   destruct (replaceN_script ap da t1 sigma ds) as [da'|] eqn:OA;try discriminate.
   destruct (replaceN_script ap db t2 (transpose sigma) (lift_scripts ds)) as [db'|] eqn:OB;try discriminate.
   inversion HO;subst out.
   pose proof (IHA _ _ _ _ _ _ _ _ _ _ _ EA HE HB HD WA OA) as BA.
   pose proof (IHB _ _ _ _ _ _ _ _ _ _ _ EB (lifted_reads _ _ _ _ _ HE) HB (lifted_bound _ _ _ HB HD) WB OB) as BB.
   change (3+normal_size da'+normal_size db'<=bound (S(a+c)) (3+normal_size da+normal_size db) b).
   apply node_bound.
   + eapply Nat.le_trans;[exact BA|];apply bound_monotone;lia.
   + eapply Nat.le_trans;[exact BB|];apply bound_monotone;lia.
 - intros d _ q IH k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   cbn [readN] in HT;destruct (witness_target t d) as [v|] eqn:EV;try discriminate.
   cbn [replaceN_script] in HO;rewrite EV in HO.
   destruct (replaceN_script ap q v sigma ds) as [q'|] eqn:OQ;try discriminate;inversion HO;subst out.
   pose proof (IH _ _ _ _ _ _ _ _ _ _ _ HT HE HB HD HW OQ) as BQ.
   change (3+step_size d+normal_size q'<=bound w (3+step_size d+normal_size q) b).
   eapply Nat.le_trans with (m:=bound w (normal_size q) b+(3+step_size d));[lia|].
   apply bound_gap;lia.
 - intros k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   destruct t;try discriminate;inversion HO;subst out.
   change (3<=bound w 1 b);apply leaf_bound;unfold base;lia.
 - intros k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   destruct t;try discriminate;inversion HO;subst out.
   apply leaf_bound;pose proof (HD f);unfold base;lia.
 - intros da IHA db IHB k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   destruct t;try discriminate;cbn [readA] in HT.
   destruct (readN t1 da) as [A|] eqn:EA;try discriminate.
   destruct (readN t2 db) as [B|] eqn:EB;try discriminate;inversion HT;subst T.
   destruct (product_view _ _ _ _ _ _ _ _ HW) as [x [y [a [c [EV [EW [WA WB]]]]]]];subst V w.
   cbn [replaceA_script] in HO.
   destruct (replaceN_script ap da t1 sigma ds) as [da'|] eqn:OA;try discriminate.
   destruct (replaceN_script ap db t2 (transpose sigma) (lift_scripts ds)) as [db'|] eqn:OB;try discriminate.
   inversion HO;subst out.
   pose proof (IHA _ _ _ _ _ _ _ _ _ _ _ EA HE HB HD WA OA) as BA.
   pose proof (IHB _ _ _ _ _ _ _ _ _ _ _ EB (lifted_reads _ _ _ _ _ HE) HB (lifted_bound _ _ _ HB HD) WB OB) as BB.
   change (5+normal_size da'+normal_size db'<=bound (S(a+c)) (3+normal_size da+normal_size db) b).
   apply product_bound.
   + eapply Nat.le_trans;[exact BA|];apply bound_monotone;lia.
   + eapply Nat.le_trans;[exact BB|];apply bound_monotone;lia.
 - intros df IHF du IHU k n t T sigma tau ds V w b out HT HE HB HD HW HO.
   destruct t;try discriminate;cbn [readA] in HT.
   destruct (readA t1 df) as [F|] eqn:EF;try discriminate.
   destruct (readN t2 du) as [U|] eqn:EU;try discriminate;inversion HT;subst T.
   destruct (application_view _ _ _ _ _ _ _ _ HW) as [x [y [a [c [h [EW [WF [WU WV]]]]]]]];subst w.
   cbn [replaceA_script] in HO.
   destruct (replaceA_script ap df t1 sigma ds) as [df'|] eqn:OF;try discriminate.
   destruct (replaceN_script ap du t2 sigma ds) as [du'|] eqn:OU;try discriminate.
   pose proof (IHF _ _ _ _ _ _ _ _ _ _ _ EF HE HB HD WF OF) as BF.
   pose proof (IHU _ _ _ _ _ _ _ _ _ _ _ EU HE HB HD WU OU) as BU.
   pose proof (atomic_result _ _ HA _ _ _ _ _ _ _ _ _ _ _ EF HE WF OF) as RF.
   pose proof (normal_result _ _ HA _ _ _ _ _ _ _ _ _ _ _ EU HE WU OU) as RU.
   pose proof (HAP _ _ _ _ _ _ _ _ _ _ RF RU WV HO) as BO.
   change (normal_size out<=bound (S(a+c+h)) (3+atomic_size df+normal_size du) b).
   eapply application_bound;[| |exact BO].
   + eapply Nat.le_trans;[exact BF|];apply bound_monotone;lia.
   + eapply Nat.le_trans;[exact BU|];apply bound_monotone;lia.
 - intros;exact I.
 - intros;exact I.
Qed.
End ReplacementReadbackWorkBound.
