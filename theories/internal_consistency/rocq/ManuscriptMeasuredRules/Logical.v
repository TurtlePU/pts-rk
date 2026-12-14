(** Rules that reuse endpoint typings from their own physical children. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRules Require Physical Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Side.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.

Lemma context_only G out c d D: derives G(PacketSchedule.packet Joint.joint out c(cj d D)).
Proof.
 rewrite Joint.components. apply and_intro;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 - eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|apply here].
 - eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty ERefl);[discriminate|apply here].
Qed.
Definition empty:Physical.at_rule RuleGraph.empty.
Proof. intros G W R lo out a ps size raw node guard credit;apply context_only. Qed.
Definition extend:Physical.at_rule RuleGraph.extend.
Proof. intros G W R lo out a ps size raw node guard credit;apply context_only. Qed.

Definition conversion:Physical.at_rule RuleGraph.conversion.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 assert(valid:1<length ps)by(rewrite size;cbn;lia).
 pose(step:=Ports.child _ _ _ _ _ _ _ _ 1 size valid credit).
 eapply Joint.rule7;[exact(and_left _ _ _ credit)|exact(Ports.grow _ _ _ _ _ _ _ _ credit)|
  apply (Conversion.premise G RuleGraph.conversion a ps 1)|exact(and_left _ _ _ step)|exact(and_right _ _ _ step)].
Qed.
Definition reflexivity_rule:Physical.at_rule RuleGraph.reflexivity_rule.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 assert(valid:0<length ps)by(rewrite size;cbn;lia).
 pose(step:=Ports.child _ _ _ _ _ _ _ _ 0 size valid credit).
 eapply Joint.rule8;[exact raw|exact(and_left _ _ _ step)|apply (Conversion.premise G RuleGraph.reflexivity_rule a ps 0)|
  exact(and_left _ _ _ credit)|exact(and_left _ _ _(and_right _ _ _ credit))].
Qed.

Definition symmetry_rule:Physical.at_rule RuleGraph.symmetry.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 assert(valid:0<length ps)by(rewrite size;cbn;lia).
 pose(parts:=Ports.sides _ _ _ _ _ _ _ _ 0 (a 0)(a 1)(a 4)(a 5)(a 6) size valid eq_refl credit).
 pose(raise:=Ports.grow _ _ _ _ _ _ _ _ credit).
 pose(short:=Conversion.premise G RuleGraph.symmetry a ps 0).
 apply Joint.equality;[exact(Side.grow _ _ _ _ _ _ raise short(and_right _ _ _ parts))|
  exact(Side.grow _ _ _ _ _ _ raise short(and_left _ _ _ parts))].
Qed.
Definition transitivity_rule:Physical.at_rule RuleGraph.transitivity_rule.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 assert(valid:1<length ps)by(rewrite size;cbn;lia).
 pose(l:=Ports.sides _ _ _ _ _ _ _ _ 0 (a 0)(a 1)(a 4)(a 5)(a 7) size ltac:(lia) eq_refl credit).
 pose(r:=Ports.sides _ _ _ _ _ _ _ _ 1 (a 0)(a 1)(a 5)(a 6)(a 7) size valid eq_refl credit).
 pose(raise:=Ports.grow _ _ _ _ _ _ _ _ credit).
 apply Joint.equality;[exact(Side.grow _ _ _ _ _ _ raise (Conversion.premise G RuleGraph.transitivity_rule a ps 0)(and_left _ _ _ l))|
  exact(Side.grow _ _ _ _ _ _ raise (Conversion.premise G RuleGraph.transitivity_rule a ps 1)(and_right _ _ _ r))].
Qed.
Print Assumptions conversion.
Print Assumptions reflexivity_rule.
Print Assumptions symmetry_rule.
Print Assumptions transitivity_rule.
