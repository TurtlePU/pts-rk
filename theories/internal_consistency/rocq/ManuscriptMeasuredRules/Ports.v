(** Each entry is recovered from the original Children row in the ticket,
    including both its tree and the joint packet at that same proof key. *)
From Stdlib Require Import List Lia.
From SourceInduction Require Assembler LiteralChildren PacketSchedule.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptTraceRegularity Require Children.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation tree W R c j := (fact R(Succ W)Tree[c;j]).
Definition ticket W R lo out k a ps :=
 Assembler.ticket(length(RuleGraph.kids k a))2442 Joint.joint W R out(codes ps)(RuleGraph.kids k a)lo.
Definition result W R lo p j:=And(tree W R p j)(PacketSchedule.packet Joint.joint lo p j).

Lemma at_slot G W R lo:forall ps js i,
 length ps=length js -> i<length ps ->
 derives G(LiteralChildren.slots(length js)Joint.joint W R lo(codes ps)js) ->
 derives G(result W R lo(nth i ps Zero)(nth i js Zero)).
Proof.
 induction ps as [|p ps rec]; intros [|j js] i len index rows;try discriminate;try (cbn in index;lia).
 pose(next:=Children.next G(length js)Joint.joint W R lo p(codes ps)j js(codes(p::ps))(eq_reflexivity _ _)rows).
 destruct i as [|i].
 - exact(and_intro _ _ _ (and_left _ _ _ next)(and_left _ _ _(and_right _ _ _ next))).
 - apply (rec js i);[cbn in len;lia|cbn in index;lia|exact(and_right _ _ _(and_right _ _ _ next))].
Qed.

Theorem child G W R lo out k a ps i (size:length ps=length(RuleGraph.kids k a))(index:i<length ps)
 (fund:derives G(ticket W R lo out k a ps)):
 derives G(result W R lo(nth i ps Zero)(nth i(RuleGraph.kids k a)Zero)).
Proof. apply(at_slot _ _ _ _ _ _ _ size index(and_right _ _ _(and_right _ _ _ fund))). Qed.

Theorem grow G W R lo out k a ps (fund:derives G(ticket W R lo out k a ps)):le G lo out.
Proof. exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2442 G lo)(and_left _ _ _(and_right _ _ _ fund))). Qed.

Theorem sides G W R lo out k a ps i d D l r T (size:length ps=length(RuleGraph.kids k a))
 (index:i<length ps)(label:nth i(RuleGraph.kids k a)Zero=ej d D l r T)
 (fund:derives G(ticket W R lo out k a ps)):derives G(Joint.sides lo(nth i ps Zero)d D l r T).
Proof.
 pose proof(child _ _ _ _ _ _ _ _ _ size index fund)as parts;rewrite label in parts.
 exact(Joint.read _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ fund)(and_left _ _ _ parts)(and_right _ _ _ parts)).
Qed.
Print Assumptions child.
Print Assumptions sides.
