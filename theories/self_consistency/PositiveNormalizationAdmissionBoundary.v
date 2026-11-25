(** Admission cannot be inferred from the two low normalization checks.
    This is a uniform counterexample for EVERY worker stage and EVERY positive
    output certificate, not a finite fuel experiment. Both inputs have actual
    accepted certificates. The original source checker excludes the loop;
    source typing/classifier information is therefore essential to admission. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
 PositiveNormalizationStratified PositiveNormalizationSourceCoverage NativeProofCodes.
Module PositiveNormalizationAdmissionBoundary.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationStratified.PositiveNormalizationStratified.
Definition leaf:=NAtomic ASort.
Definition variable:=NAtomic AVar.
Definition body:=NAtomic(AApplication AVar variable).
Definition delta:Term nat 0:=lam(𝓤 0)(app(var fzero)(var fzero)).
Definition delta_certificate:=NLambda leaf body.
Definition omega:=app delta delta.
Theorem delta_checked:checkN delta delta_certificate=true.
Proof. reflexivity. Qed.
Lemma substitution_worker r:substitute_at r=sub_worker(apply_at r).
Proof. destruct r;reflexivity. Qed.
Lemma next_stage r:
 apply_at(S r)0 delta_certificate delta delta delta_certificate=
 option_map(fun d=>NExpand(WBeta leaf delta_certificate)d)
  (apply_at r 0 delta_certificate delta delta delta_certificate).
Proof.
 change(option_map(fun d=>NExpand(WBeta leaf delta_certificate)d)
  (substitute_at r 0 0 body(app(var fzero)(var fzero))delta delta_certificate)=
  option_map(fun d=>NExpand(WBeta leaf delta_certificate)d)
   (apply_at r 0 delta_certificate delta delta delta_certificate)).
 rewrite substitution_worker.
 change(option_map(fun d=>NExpand(WBeta leaf delta_certificate)d)
  (option_map forget_atomic(option_map(@inr ACert NCert)
   (apply_at r 0 delta_certificate delta delta delta_certificate)))=
  option_map(fun d=>NExpand(WBeta leaf delta_certificate)d)
   (apply_at r 0 delta_certificate delta delta delta_certificate)).
 destruct(apply_at r 0 delta_certificate delta delta delta_certificate);reflexivity.
Qed.
Theorem every_stage_rejects r:
 apply_at r 0 delta_certificate delta delta delta_certificate=None.
Proof. induction r;[reflexivity|rewrite next_stage,IHr;reflexivity]. Qed.
Lemma lambda_has_no_witness w:witness_target delta w=None.
Proof. destruct w;reflexivity. Qed.
Lemma lambda_not_atomic a:checkA delta a=false.
Proof. destruct a;reflexivity. Qed.
Theorem omega_not_checked d:checkN omega d=false.
Proof.
 induction d as[a|da IHa db IHb|w q IHq].
 - destruct a as[| |da db|af du];try reflexivity.
   change(checkA delta af && checkN delta du=false).
   rewrite lambda_not_atomic;reflexivity.
 - reflexivity.
 - destruct w as[da du|w].
   + change((@checkN 0(𝓤 0)da && checkN delta du) && checkN omega q=false).
     rewrite IHq;apply andb_false_r.
   + cbn[checkN omega witness_target].
     rewrite lambda_has_no_witness;reflexivity.
Qed.
Theorem normalization_inputs_do_not_admit_application:
 ~ (forall n(f u:Term nat n)df du,
   checkN f df=true ->checkN u du=true ->
   exists d,checkN(app f u)d=true).
Proof.
 intro H;destruct(H 0 delta delta delta_certificate delta_certificate
 delta_checked delta_checked)as[d Hd].
 change(checkN omega d=true)in Hd;rewrite omega_not_checked in Hd;discriminate.
Qed.
Theorem no_stage_selector_suffices
 (choose:forall n,NCert->Term nat n->Term nat n->NCert->nat):
 apply_at(choose 0 delta_certificate delta delta delta_certificate)
  0 delta_certificate delta delta delta_certificate=None.
Proof. apply every_stage_rejects. Qed.
Theorem original_source_excludes_loop(p:NativeProofCodes.NativeProofCodes.Certificate 0):
 NativeProofCodes.NativeProofCodes.subject p=omega ->
 NativeProofCodes.NativeProofCodes.check ε p=false.
Proof.
 intro E;destruct(NativeProofCodes.NativeProofCodes.check ε p)eqn:H;[|reflexivity].
 destruct(PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.closed_source_succeeds p H)
 as[d[HD HC]].
 rewrite E,omega_not_checked in HC;discriminate.
Qed.
End PositiveNormalizationAdmissionBoundary.
Print Assumptions PositiveNormalizationAdmissionBoundary.delta_checked.
Print Assumptions PositiveNormalizationAdmissionBoundary.every_stage_rejects.
Print Assumptions PositiveNormalizationAdmissionBoundary.omega_not_checked.
Print Assumptions PositiveNormalizationAdmissionBoundary.normalization_inputs_do_not_admit_application.
Print Assumptions PositiveNormalizationAdmissionBoundary.no_stage_selector_suffices.
Print Assumptions PositiveNormalizationAdmissionBoundary.original_source_excludes_loop.
