(** Measured regularity of original equality conversion (rule 15). *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredEqConversion Require Publish.
From ManuscriptMeasuredRules Require Physical Generic Stronger Classifier Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side Reserve.
From ManuscriptFormationGraph Require RuleGraph.
From SourceInduction Require PacketSchedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Module Rule15 := ManuscriptMeasuredEqConversion.Rows.
Local Abbreviation node:=RuleGraph.conversion_eq.
Local Abbreviation packet:=PacketSchedule.packet.
Local Abbreviation rich:=ManuscriptMeasuredRules.Classifier.joint.

Theorem components G W R lo out (a:env) p r (c:=Rule15.root a p r)
 (raw:derives G(model W R(Succ W)))
 (parent:derives G(fact R(Succ W)Tree[c;RuleGraph.label node a]))
 (guard:derives G(RuleGraph.guard W R node a))(ticket:derives G(Ports.ticket W R lo out node a[p;r])):
 derives G(And(packet Joint.joint out c(RuleGraph.label node a))(Reserve.typed out(a 0)(a 1)(a 7)c)).
Proof.
 pose(first:=Ports.sides G W R lo out node a[p;r]0(a 0)(a 1)(a 4)(a 5)(a 6)eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(second:=Ports.sides G W R lo out node a[p;r]1(a 0)(a 1)(a 6)(a 7)(unary TSort(a 8))eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(equation:=and_left _ _ _(Ports.child G W R lo out node a[p;r]1 eq_refl ltac:(cbn;lia)ticket)).
 pose(wl:=and_left _ _ _ ticket).
 pose(cl:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 parent)wl).
 destruct(Rule15.slots G p r)as [ps rs].
 pose(paid:=Rule15.charge G a p r).
 assert(each:forall side,derives G(Side.saved lo(Rule15.typing side a)p)).
 { intros [];[exact(and_right _ _ _ first)|exact(and_left _ _ _ first)]. }
 pose(data:=fun side=>Publish.Data G W R lo a side p r(Rule15.clock p r)c
   raw wl guard equation(each side)ps rs paid cl).
 pose(fee:=and_left _ _ _(and_right _ _ _ ticket)).
 apply and_intro.
 - apply(Joint.equality G out c(a 0)(a 1)(a 4)(a 5)(a 7)).
   + exact(Publish.saved _ _ _ _ out _ _ _ _ _ _(data false)fee).
   + exact(Publish.saved _ _ _ _ out _ _ _ _ _ _(data true)fee).
 - exact(Side.classify _ _ _ _ _ _ (a 8)r c(Ports.grow _ _ _ _ _ _ _ _ ticket)
     (transitive _ _ _ _ rs(ArithmeticCallBounds.forget_successor _ _ _ paid))(and_right _ _ _ second)).
Qed.

Definition at_rule:Physical.at_rule node.
Proof.
 intros G W R lo out a ps size raw parent guard ticket.
 destruct ps as [|p [|r [|j rest]]];try discriminate.
 exact(and_left _ _ _(components _ _ _ _ _ _ _ _ raw parent guard ticket)).
Qed.

Definition classified:Generic.at_rule rich node.
Proof.
 intros G W R lo out a ps size raw parent guard ticket.
 destruct ps as [|p [|r [|j rest]]];try discriminate.
 pose(data:=components _ _ _ _ _ _ _ _ raw parent guard(Stronger.forget _ _ _ _ _ _ _ _ size parent ticket)).
 exact(ManuscriptMeasuredRules.Classifier.put G out _ (a 0)(a 1)(a 4)(a 5)(a 7)
   (and_left _ _ _ data)(and_right _ _ _ data)).
Qed.
Print Assumptions components.
Print Assumptions at_rule.
Print Assumptions classified.
