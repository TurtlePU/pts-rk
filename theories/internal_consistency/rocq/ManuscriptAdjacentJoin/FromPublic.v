(** Two independently tagged occurrences of a dependent body agree after
    changing its most recent declaration along the source equality. *)
From ManuscriptAdjacentTransport Require Context.
From ManuscriptAdjacentJoin Require Installed.
From ManuscriptTransportBoard Require Gather.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation le G n m := (derives G(Le n m)).

Theorem agree G trace tags B R V H a d c h x T y u cap lhs rhs
 (D:Public.inputs G B R V H a d c h x T y u)
 (C:Context.comparison G trace tags B cap a x lhs rhs)
 (insert_height:le G(Insertion.ceiling a h)cap)
 (operand_height:le G(Converted.height a d)cap)
 (cut_height:le G(Endpoint.fee a d h)cap):derives G(Eq lhs rhs).
Proof.
 eapply(Gather.from_inputs G B R V H a d c h x T y u cap cap (Eq lhs rhs)
   D insert_height operand_height cut_height).
 intros J f m s r v cu hu p hp full labels raised marks supply chosen.
 destruct chosen as [lookup height paid before body body_fee after offset].
 exact(Installed.compare supply (ManuscriptAdjacentTransport.Context.move _ _ _ _ _ _ _ _ _ _ _ m C)
   cu hu p hp full labels raised marks lookup height paid before body body_fee after offset).
Qed.
Print Assumptions agree.
