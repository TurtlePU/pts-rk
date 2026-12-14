(** Signed equality of dependent products at an anchored original rule 12. *)
From ManuscriptSignedBinders Require Transport.
From ManuscriptSignedProduct Require Assembly.
From ManuscriptProductDigit Require Strong.
From ManuscriptProductInversion Require Inversion.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptSignedAnchor Require Walk.

Theorem rule (sync : Transport.service) : Walk.branch RuleGraph.product_eq.
Proof.
  exact (Assembly.at_services Strong.physical_strong Inversion.run sync).
Qed.

Print Assumptions rule.
