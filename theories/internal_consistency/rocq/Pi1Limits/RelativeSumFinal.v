(** The two compactness steps meet at one literal Hilbert proof of the
    pair translation. The same six local arithmetic laws work at every margin. *)
From Hw Require Import Theories Syntax Hilbert FullNATInterpretation EAInterpretation
 CertifiedProofSearch.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeSumDeep RelativeSumLocal ZeroMarginLaws ZeroMarginRemoval.
Unset Implicit Arguments.
Section TransferResult.
Variable deep:RelativeSumDeep.uniform.
Variable arithmetic:ZeroMarginLaws.certificate.
Variable sums:RelativeSumLocal.certificate.
Theorem forward phi (ok:pi1_pred_sentenceb phi=true)
 (source:Provable TEA(ea_double_superexp_translation phi)):Provable TH(full_nat_translation 0 phi).
Proof.
 destruct(RelativeSumDeep.compact deep phi ok source)as[n pair_proof].
 exact(ZeroMarginRemoval.remove arithmetic sums n phi ok pair_proof).
Qed.
Definition family phi (ok:pi1_pred_sentenceb phi=true)
 (source:Provable TEA(ea_double_superexp_translation phi)):Transfer.family(full_nat_translation 0 phi):=
 @Transfer.from_certificate _ _ (certificate_ok(@certified_single_proof TH _ (forward phi ok source))).
End TransferResult.
Print Assumptions forward.
Print Assumptions family.
