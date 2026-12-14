(** The reserved bank width covers the child's compact trace credit and
    the key of the rebuilt abstraction. Neither width appears in the key price. *)
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedPrice Require Once.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition height := Once.height.
Definition limit d h := Double.ceiling(height d h).
Definition reserve d h := Add(Once.selected_height d h)(limit d h).
Lemma trace G d h:derives G(Le(Once.selected_height d h)(reserve d h)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma key G d h:derives G(Le(limit d h)(reserve d h)).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
