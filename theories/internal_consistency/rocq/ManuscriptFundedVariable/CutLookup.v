(** Lookup at a surviving index on the actual cut tape. *)
From ManuscriptFundedLookup Require Survivor.
From ManuscriptFundedVariable Require Visit.
From ManuscriptFundedStructural Require Stage.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem at_site:Visit.surviving true.
Proof.
 intros G e v s a ps n g tape w m j D index.
 pose(root:=Stage.roots D);pose(fees:=Stage.fees D).
 eapply(Survivor.at_tip G e w tape(v 6)n(a 2)m(a 5)j(a 6)(w 17)(Stage.setup D)(Stage.geometry D)).
 - part fees.
 - part fees.
 - part root.
 - part root.
 - part root.
 - exact(Visit.depth D).
 - exact(Visit.context_row D).
 - exact(Stage.num D).
 - exact(Stage.context_row D).
 - exact(Stage.history D).
 - exact(Visit.old_lookup D).
 - exact(Visit.classifier D).
 - exact index.
Qed.
Print Assumptions at_site.
