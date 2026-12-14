(** Measured and freshly allocated original application formation with
    decidable clause dispatch on the source proof. *)
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFundedReplay Require Replay Scheduled AtOperator.

Definition measured G W R V H Q S b cap q d D A ds u B g U K c h y:=
 Replay.from_data G W R V H Q S b cap q d D A ds u B g U K c h y Clauses.covered.

Definition allocated G W R q d D A ds u B g c n f y i vi g0 max mx Z:=
 Scheduled.from_application G W R q d D A ds u B g c n f y i vi g0 max mx Z Clauses.covered.

Definition at_operator G W R V H Q S b U K a g p q:=
 AtOperator.from_digits G W R V H Q S b U K a g p q Clauses.covered.
Print Assumptions measured.
Print Assumptions allocated.
Print Assumptions at_operator.
