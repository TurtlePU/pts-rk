(** A successful literal worker is independent of excess stage allowance.
    Increasing the allowance preserves the exact returned certificate, without
    typing or checking premises. This permits output bounds at an actual
    formation grade to apply to the conservative executable source budget.
    It does not by itself compare histories, charges or native witnesses. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified.

Module PositiveNormalizationStageStability.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified.

Definition AppExtends (ap aq:AppWorker) :=
  forall n d f u du out, ap n d f u du=Some out -> aq n d f u du=Some out.
Definition SubExtends (sb sc:SubWorker) :=
  forall m n d t u du out, sb m n d t u du=Some out -> sc m n d t u du=Some out.

Theorem substitution_success_extension ap aq : AppExtends ap aq ->
 (forall d m n t u du out,
   @subN_with ap d m n t u du=Some out -> @subN_with aq d m n t u du=Some out) /\
 (forall d m n t u du out,
   @subA_with ap d m n t u du=Some out -> @subA_with aq d m n t u du=Some out) /\
 (forall d m n t u du out,
   @subW_with ap d m n t u du=Some out -> @subW_with aq d m n t u du=Some out).
Proof.
  intro HA;apply certificates_induction.
  - intros a IH m n t u du out H;cbn[subN_with]in *.
    destruct(subA_with ap a t u du)as[q|]eqn:E;cbn[option_map]in H;try discriminate.
    now rewrite(IH m n t u du q E).
  - intros da IHA db IHB m n t u du out H;destruct t;cbn[subN_with]in *;try discriminate.
    destruct(subN_with ap da t1 u du)as[a|]eqn:EA;try discriminate.
    destruct(@subN_with ap db (S m)n t2 u du)as[b|]eqn:EB;try discriminate.
    now rewrite(IHA m n t1 u du a EA),(IHB (S m)n t2 u du b EB).
  - intros w IHW q IHQ m n t u du out H;cbn[subN_with]in *.
    destruct(witness_target t w)as[v|]eqn:EV;try discriminate.
    destruct(subW_with ap w t u du)as[w'|]eqn:EW;try discriminate.
    destruct(subN_with ap q v u du)as[q'|]eqn:EQ;try discriminate.
    now rewrite(IHW m n t u du w' EW),(IHQ m n v u du q' EQ).
  - intros m n t u du out H;exact H.
  - intros m n t u du out H;exact H.
  - intros da IHA db IHB m n t u du out H;destruct t;cbn[subA_with]in *;try discriminate.
    destruct(subN_with ap da t1 u du)as[a|]eqn:EA;try discriminate.
    destruct(@subN_with ap db (S m)n t2 u du)as[b|]eqn:EB;try discriminate.
    now rewrite(IHA m n t1 u du a EA),(IHB (S m)n t2 u du b EB).
  - intros df IHF dx IHX m n t u du out H;destruct t;cbn[subA_with]in *;try discriminate.
    destruct(subA_with ap df t1 u du)as[[a|q]|]eqn:EF;try discriminate;
    destruct(subN_with ap dx t2 u du)as[x|]eqn:EX;try discriminate.
    + now rewrite(IHF m n t1 u du (inl a) EF),(IHX m n t2 u du x EX).
    + rewrite(IHF m n t1 u du (inr q) EF),(IHX m n t2 u du x EX).
      destruct(ap (m+n)q (t1 ◁ᵢ u)(t2 ◁ᵢ u)x)as[z|]eqn:EZ;
        cbn[option_map]in H;try discriminate.
      now rewrite(HA _ _ _ _ _ _ EZ).
  - intros da IHA dx IHX m n t u du out H;destruct t;cbn[subW_with]in *;try discriminate.
    destruct t1;try discriminate.
    destruct(subN_with ap da t1_1 u du)as[a|]eqn:EA;try discriminate.
    destruct(subN_with ap dx t2 u du)as[x|]eqn:EX;try discriminate.
    now rewrite(IHA m n t1_1 u du a EA),(IHX m n t2 u du x EX).
  - intros w IH m n t u du out H;destruct t;cbn[subW_with]in *;try discriminate.
    destruct(subW_with ap w t1 u du)as[q|]eqn:E;cbn[option_map]in H;try discriminate.
    now rewrite(IH m n t1 u du q E).
Qed.

Corollary sub_worker_success_extension ap aq :
 AppExtends ap aq -> SubExtends(sub_worker ap)(sub_worker aq).
Proof. intros H m n d;apply(substitution_success_extension ap aq H). Qed.

Theorem application_success_extension sb sc : SubExtends sb sc ->
 AppExtends(app_worker sb)(app_worker sc).
Proof.
  intros HS n d;revert n;induction d as[a|da IHA db IHB|w q IH];intros n f u du out H;
    cbn[app_worker app_with]in *.
  - exact H.
  - destruct f;try discriminate.
    destruct(sb 0 n db f2 u du)as[q|]eqn:E;cbn[option_map]in H;try discriminate.
    now rewrite(HS _ _ _ _ _ _ _ E).
  - destruct(witness_target f w)as[g|]eqn:EG;try discriminate.
    destruct(app_with sb q g u du)as[d|]eqn:E;cbn[option_map]in H;try discriminate.
    pose proof(IH n g u du d E)as EQ.
    change(app_with sc q g u du=Some d)in EQ;now rewrite EQ.
Qed.

Theorem workers_successor_stable r :
 AppExtends(apply_at r)(apply_at(S r)) /\
 SubExtends(substitute_at r)(substitute_at(S r)).
Proof.
  induction r as[|r[HA HS]].
  - assert(H:AppExtends(apply_at 0)(apply_at 1))by(intros n d f u du out E;discriminate).
    split;[exact H|apply sub_worker_success_extension;exact H].
  - assert(H:AppExtends(apply_at(S r))(apply_at(S(S r)))).
    { apply application_success_extension;exact HS. }
    split;[exact H|apply sub_worker_success_extension;exact H].
Qed.

Theorem workers_stage_stable r q : r<=q ->
 AppExtends(apply_at r)(apply_at q) /\
 SubExtends(substitute_at r)(substitute_at q).
Proof.
  intro H;induction H as[|q H[HA HS]].
  - split;unfold AppExtends,SubExtends;intros;assumption.
  - destruct(workers_successor_stable q)as[EA ES];split.
    + intros n d f u du out E;apply EA,HA,E.
    + intros m n d t u du out E;apply ES,HS,E.
Qed.

Corollary application_stage_stable r q : r<=q ->
 AppExtends(apply_at r)(apply_at q).
Proof. intro H;exact(proj1(workers_stage_stable r q H)). Qed.
Corollary substitution_stage_stable r q : r<=q ->
 SubExtends(substitute_at r)(substitute_at q).
Proof. intro H;exact(proj2(workers_stage_stable r q H)). Qed.

End PositiveNormalizationStageStability.
Print Assumptions PositiveNormalizationStageStability.substitution_success_extension.
Print Assumptions PositiveNormalizationStageStability.application_success_extension.
Print Assumptions PositiveNormalizationStageStability.workers_stage_stable.
