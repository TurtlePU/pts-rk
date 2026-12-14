(** Recover both original services and their inclusion from the ordinary
    formation trace, before choosing a rule or a lookup. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation TraceEntry Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Section Trace.
Context G t tags (world:Agreement.trace G t tags).
Local Definition entry:=Agreement.entry _ _ _ world.
Definition raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry)).
Definition source:derives G(model(t 20)(t 21)(Succ(t 20))):=and_left _ _ _(and_left _ _ _ entry).
Theorem included:derives G(Le(t 20)(t 0)).
Proof.
 exact(Formation.original_width G(TraceEntry.initial t)(t 0)
  (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
Qed.
Theorem number d n (original:derives G(fact(t 21)(Succ(t 20))Natural[d;n])):
 derives G(fact(t 1)(Succ(t 0))Natural[d;n]).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ included source raw original). Qed.
End Trace.
Print Assumptions included.
Print Assumptions number.
