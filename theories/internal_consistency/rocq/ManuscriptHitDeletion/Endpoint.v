(** Direct principal-hit entry from two judgments in one raw/six/labels bank. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachSubstitution Require Inputs.
From ManuscriptHitDeletion Require Principal Fields.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cut:=Computation.cut.

Definition input G W R V H L K a (m:Models.models G W R V H L K)
 (body:derives G(Computation.old_body V H L K a))(operand:derives G(Computation.old_operand V H L K a)):
 derives G(Inputs.assumptions W R V H L K a):=
 and_intro _ _ _ (Models.raw m)(and_intro _ _ _(Models.six m)
  (and_intro _ _ _(Models.labels m)(and_intro _ _ _ body operand))).

Definition from_pairs G W R V H L K a U P x y Z (m:Models.models G W R V H L K)
 (body:derives G(Computation.old_body V H L K a))(operand:derives G(Computation.old_operand V H L K a))
 (physical:derives G(model U P(Succ U)))(subject:derives G(cut U P(a 11)(a 6)x))
 (marks:derives G(cut U P(a 12)(a 7)y))
 (use:forall J f,moves G J f->forall R' H' K' S q T,
 Principal.at_wires J(rn f W)(rn f V)(rn f L)(act f a)(rn f x)(rn f y)T R' H' K' S q->
 derives J(rename_formula f Z)):derives G Z:=
 Principal.from_cuts G W R V H L K a U P x y Z(input _ _ _ _ _ _ _ _ m body operand)
  physical subject marks use.

(** When the principal body classifier and operand agree with those of the
    application's recorded cut, use that application's result type literally. *)
Theorem unchanged G W R V H L K a U P x y F D u B T Z (m:Models.models G W R V H L K)
 (body:derives G(Computation.old_body V H L K a))(operand:derives G(Computation.old_operand V H L K a))
 (physical:derives G(model U P(Succ U)))(subject:derives G(cut U P(a 11)(a 6)x))
 (marks:derives G(cut U P(a 12)(a 7)y))(raw:derives G(model F D(Succ F)))
 (same_operand:derives G(Eq u(a 11)))(same_body_type:derives G(Eq B(a 8)))
 (family:derives G(cut F D u B T))
 (use:forall J f,moves G J f->forall R' H' K' S q,
 Principal.at_wires J(rn f W)(rn f V)(rn f L)(act f a)(rn f x)(rn f y)(rn f T)R' H' K' S q->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Principal.from_three G W R V H L K a U P x y F D T Z
   (input _ _ _ _ _ _ _ _ m body operand) physical subject marks raw);[|exact use].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;u;B;T]);[|exact family].
 exact(eq_reflexivity _ _,(same_operand,(same_body_type,(eq_reflexivity _ _,tt)))).
Qed.
Print Assumptions from_pairs.
Print Assumptions unchanged.
