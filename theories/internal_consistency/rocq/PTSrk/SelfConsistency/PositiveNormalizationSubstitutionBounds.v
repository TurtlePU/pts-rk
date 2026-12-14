(** A returned CERTIFICATE-CODE TREE bound for stage-zero substitution.
    It counts the existing finite serialization, not original term size,
    execution-history size, native reduction time or admission resources.
    No checking, typing or well-formed-context premise is required. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionHistory.

Module PositiveNormalizationSubstitutionBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.
Import PositiveNormalizationSerialization.PositiveNormalizationSerialization.
Import PositiveNormalizationStratified.PositiveNormalizationStratified.
Import PositiveNormalizationSubstitutionHistory.PositiveNormalizationSubstitutionHistory.

Definition normal_size d := code_size(encodeN d).
Definition atomic_size d := code_size(encodeA d).
Definition step_size d := code_size(encodeW d).
Definition atomic_result_size d :=
  match d with inl a=>atomic_size a|inr q=>normal_size q end.
Definition result_size {A}(measure:A->nat)(out:option A) :=
  match out with Some d=>measure d|None=>0 end.

Lemma code_size_positive c : 1<=code_size c.
Proof. destruct c;cbn[code_size];lia. Qed.

Theorem history_certificate_bounds :
  (forall m n d t u du out, NH m n d t u du out ->
    result_size normal_size out <= normal_size d * normal_size du) /\
  (forall m n d t u du out, AH m n d t u du out ->
    result_size atomic_result_size out <= atomic_size d * normal_size du) /\
  (forall m n d t u du out, WH m n d t u du out ->
    result_size step_size out <= step_size d * normal_size du).
Proof.
  apply histories_induction;intros;
    pose proof(code_size_positive(encodeN du))as HD;
    repeat match goal with o:option _|-_=>destruct o end;
    repeat match goal with a:atomic_or_normal|-_=>destruct a end;
    cbn[result_size atomic_result_size normal_size atomic_size step_size
      pair_result option_map forget_atomic encodeN encodeA encodeW code_size]in *;
    unfold normal_size,atomic_size,step_size in *;nia.
Qed.

Corollary successful_nh_bound m n d t u du out :
  NH m n d t u du (Some out) ->
  code_size(encodeN out) <= code_size(encodeN d)*code_size(encodeN du).
Proof. apply history_certificate_bounds. Qed.
Corollary successful_ah_bound m n d t u du out :
  AH m n d t u du (Some out) ->
  atomic_result_size out <= code_size(encodeA d)*code_size(encodeN du).
Proof. apply history_certificate_bounds. Qed.
Corollary successful_wh_bound m n d t u du out :
  WH m n d t u du (Some out) ->
  code_size(encodeW out) <= code_size(encodeW d)*code_size(encodeN du).
Proof. apply history_certificate_bounds. Qed.

Theorem substitute_zero_certificate_bound m n d t u du out :
  substitute_at 0 m n d t u du=Some out ->
  code_size(encodeN out) <= code_size(encodeN d)*code_size(encodeN du).
Proof. intro H;apply(successful_nh_bound m n d t u du out);now apply nh_iff. Qed.

End PositiveNormalizationSubstitutionBounds.
Print Assumptions PositiveNormalizationSubstitutionBounds.history_certificate_bounds.
Print Assumptions PositiveNormalizationSubstitutionBounds.substitute_zero_certificate_bound.
