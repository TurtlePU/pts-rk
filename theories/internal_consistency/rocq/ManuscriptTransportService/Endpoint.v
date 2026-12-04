(** The physical changed-domain transport for both signed equality binders. *)
From ManuscriptTransportService Require AtSource Service.
From ManuscriptSignedBinders Require Transport.
From ManuscriptAdjacentJoin Require FromPublic.

Theorem service : Transport.service.
Proof. exact (Service.from_public FromPublic.agree). Qed.
Print Assumptions service.
