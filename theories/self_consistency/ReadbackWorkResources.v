(** Constructed successful scripts with explicit tree and numerical bounds.
    The finite-carrier premise bounds normal-form beta bodies only, never the
    output readback. These are native estimates, not internal EA soundness. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
 PositiveNormalizationSerialization PositiveNormalizationReadback
 PositiveNormalizationReadbackWorkers PositiveNormalizationSubstitutionBounds
 NormalizationScriptWorkers NormalFormWorkerWork NormalFormWorkCarrier
 ReadbackWorkArithmetic ReplacementReadbackWorkBound ApplicationReadbackWorkBound
 ReadbackTreeCodeEnvelope ArithmeticTreeCodes.
Module ReadbackWorkResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationReadback.PositiveNormalizationReadback
 PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 NormalizationScriptWorkers.NormalizationScriptWorkers
 NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkCarrier.NormalFormWorkCarrier
 ReadbackWorkArithmetic.ReadbackWorkArithmetic
 ReplacementReadbackWorkBound.ReplacementReadbackWorkBound
 ApplicationReadbackWorkBound.ApplicationReadbackWorkBound.

Theorem replacement r k n d (t T:Term nat k) (sigma tau:Fin k->Term nat n) ds V w b :
 readN t d=Some T -> EnvironmentReads sigma tau ds -> 3<=b -> ScriptsBound ds b ->
 ReplaceWork r k n T tau V w ->
 exists out, snd (script_workers r) k n d t sigma ds=Some out /\
 readN (replace sigma t) out=Some V /\ normal_size out<=bound w (normal_size d) b.
Proof.
 intros HT HE HB HD HW.
 pose proof (proj2 (workers_related r) _ _ _ _ _ _ _ _ HT HE) as HR.
 rewrite (proj1 work_sound _ _ _ _ _ _ _ HW) in HR.
 destruct (snd (script_workers r) k n d t sigma ds) as [out|] eqn:HO;[|contradiction].
 exists out;split;[reflexivity|];split;[exact HR|].
 exact (proj2 (workers_bound r) _ _ _ _ _ _ _ _ _ _ _ _ HT HE HB HD HW HO).
Qed.
Theorem application r n d (f u F U V:Term nat n) du w :
 readN f d=Some F -> readN u du=Some U -> ApplyWork r n F U V w ->
 exists out, fst (script_workers r) n d f u du=Some out /\
 readN (app f u) out=Some V /\ normal_size out<=bound w (normal_size d) (normal_size du).
Proof.
 intros HF HU HW.
 pose proof (proj1 (workers_related r) _ _ _ _ _ _ _ HF HU) as HR.
 rewrite (proj2 work_sound _ _ _ _ _ _ HW) in HR.
 destruct (fst (script_workers r) n d f u du) as [out|] eqn:HO;[|contradiction].
 exists out;split;[reflexivity|];split;[exact HR|].
 exact (proj1 (workers_bound r) _ _ _ _ _ _ _ _ _ _ HF HU HW HO).
Qed.

Definition tree_limit carrier s b:=bound (ceiling carrier) s b.
Definition code_limit carrier s b:=ReadbackTreeCodeEnvelope.envelope (tree_limit carrier s b).

Theorem replacement_in_carrier carrier r k n d (t T:Term nat k)
 (sigma tau:Fin k->Term nat n) ds V w b (HW:ReplaceWork r k n T tau V w) :
 r<=carrier -> nodes T<=carrier -> replacement_bodies carrier _ _ _ _ _ _ _ HW ->
 readN t d=Some T -> EnvironmentReads sigma tau ds -> 3<=b -> ScriptsBound ds b ->
 exists out, snd (script_workers r) k n d t sigma ds=Some out /\
 readN (replace sigma t) out=Some V /\
 normal_size out<=tree_limit carrier (normal_size d) b /\
 ArithmeticTreeCodes.encode (encodeN out)<code_limit carrier (normal_size d) b.
Proof.
 intros HR HC HF HT HE HB HD.
 destruct (replacement _ _ _ _ _ _ _ _ _ _ _ _ HT HE HB HD HW) as [out [HO [HN HS]]].
 assert (HBnd:normal_size out<=tree_limit carrier (normal_size d) b).
 { eapply Nat.le_trans;[exact HS|];apply bound_work_monotone.
   exact (replacement_ceiling _ _ _ _ _ _ _ _ HW HR HC HF). }
 exists out;repeat split;try assumption;apply ReadbackTreeCodeEnvelope.tree_bound;exact HBnd.
Qed.
Theorem application_in_carrier carrier r n d (f u F U V:Term nat n) du w
 (HW:ApplyWork r n F U V w) :
 r<=carrier -> application_bodies carrier _ _ _ _ _ _ HW ->
 readN f d=Some F -> readN u du=Some U ->
 exists out, fst (script_workers r) n d f u du=Some out /\
 readN (app f u) out=Some V /\
 normal_size out<=tree_limit carrier (normal_size d) (normal_size du) /\
 ArithmeticTreeCodes.encode (encodeN out)<code_limit carrier (normal_size d) (normal_size du).
Proof.
 intros HR HC HF HU.
 destruct (application _ _ _ _ _ _ _ _ _ _ HF HU HW) as [out [HO [HN HS]]].
 assert (HBnd:normal_size out<=tree_limit carrier (normal_size d) (normal_size du)).
 { eapply Nat.le_trans;[exact HS|];apply bound_work_monotone.
   exact (application_ceiling _ _ _ _ _ _ _ HW HR HC). }
 exists out;repeat split;try assumption;apply ReadbackTreeCodeEnvelope.tree_bound;exact HBnd.
Qed.
End ReadbackWorkResources.
