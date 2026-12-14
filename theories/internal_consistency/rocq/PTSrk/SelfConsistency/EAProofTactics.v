(** Common proof steps in the object-language EA calculus. *)
From PTSrk.SelfConsistency Require ElementaryArithmetic.
Import ElementaryArithmetic.ElementaryArithmetic.

Ltac ea_project evidence :=
  first [ exact evidence
        | exact (and_left _ _ _ evidence)
        | let tail := constr:(and_right _ _ _ evidence) in
          ea_project tail ].

Ltac ea_transport move evidence law :=
  let moved := fresh in
  pose proof (move _ evidence) as moved;
  rewrite law in moved;
  exact moved.

(** Each import provides just the spelling used by that proof module. *)
Module ProjectField.
  Ltac field h := ea_project h.
End ProjectField.
Module ProjectGet.
  Ltac get h := ea_project h.
End ProjectGet.
Module TransportLift.
  Ltac lift m h law := ea_transport m h law.
End TransportLift.
