(** Original physical rules specialized to the joint endpoint induction. *)
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Generic.
Definition at_rule := Generic.at_rule Joint.joint.
Definition length_kids := Generic.length_kids.
Definition labels := Generic.labels.
Definition keys := Generic.keys.
Definition children := Generic.children.
Definition initial := Generic.initial.
Definition guards := Generic.guards.
Definition builder := Generic.builder Joint.joint.
Print Assumptions builder.
