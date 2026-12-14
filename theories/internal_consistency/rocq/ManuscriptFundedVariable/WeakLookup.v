(** Recover the surviving variable lookup in the caller's raw table.
    Both auxiliary models are local to the deduction. *)
From Stdlib Require Import List.
From ManuscriptFundedWeakLookup Require Endpoint.
From ManuscriptFundedVariable Require Visit.
From ManuscriptFundedStructural Require Stage.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem at_site:Visit.surviving false.
Proof.
 intros G e v s a ps n g tape w m j D index.
 pose(fees:=Stage.fees D).
 eapply(ManuscriptFundedWeakLookup.Endpoint.at_tip G e w tape(v 6)n g(a 2)m(a 5)j(a 6)(w 17)
   (Stage.setup D)(Stage.geometry D)).
 - part fees.
 - part fees.
 - exact(Stage.roots D).
 - exact(Stage.history D).
 - exact(Visit.depth D).
 - exact(Visit.context_row D).
 - exact(Visit.old_lookup D).
 - exact(Stage.num D).
 - exact(Stage.context_row D).
 - exact(Visit.classifier D).
 - exact index.
Qed.
Print Assumptions at_site.
