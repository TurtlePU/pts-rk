(** Close the erased-substitution agreement with the registered theorem on
    actual raw and six-rule tables. *)
From ManuscriptSourceStageTyping Require ApplicationPair.
From ManuscriptErasedCutAgreement Require Agreement.
From ManuscriptUntaggedEquality Require InstanceModels.
Definition from_children := ApplicationPair.from_children Agreement.agrees.
Definition fits := InstanceModels.after_projection.
Print Assumptions from_children.
Print Assumptions fits.
