(** Carry classifier regularity through the original context, conversion,
    application and logical rules without allocating a new proof of equality. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRules Require Classifier Generic Stronger Ports Logical Physical.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptTraceRegularity Require Trace ApplicationCase.
From SourceInduction Require PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation ordinary:=Joint.joint.
Local Abbreviation rich:=ManuscriptMeasuredRules.Classifier.joint.
Local Abbreviation packet:=PacketSchedule.packet.

Lemma at_context G z c d D (old:derives G(packet ordinary z c(cj d D))):derives G(packet rich z c(cj d D)).
Proof. rewrite ManuscriptMeasuredRules.Classifier.components;apply and_intro;[exact old|].
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty ERefl);[discriminate|apply here].
Qed.
Lemma at_typing G z c d D t T (old:derives G(packet ordinary z c(tj d D t T))):derives G(packet rich z c(tj d D t T)).
Proof. rewrite ManuscriptMeasuredRules.Classifier.components;apply and_intro;[exact old|].
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|apply here].
Qed.

Definition empty:Generic.at_rule rich RuleGraph.empty.
Proof. intros G W R lo out a ps size raw node guard credit;apply at_context,Logical.context_only. Qed.
Definition extend:Generic.at_rule rich RuleGraph.extend.
Proof. intros G W R lo out a ps size raw node guard credit;apply at_context,Logical.context_only. Qed.
Definition conversion:Generic.at_rule rich RuleGraph.conversion.
Proof. intros G W R lo out a ps size raw node guard credit;apply at_typing.
 exact(Logical.conversion _ _ _ _ _ _ _ size raw node guard(Stronger.forget _ _ _ _ _ _ _ _ size node credit)).
Qed.
Definition application:Generic.at_rule rich RuleGraph.application.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 destruct ps as [|p [|q [|s tail]]];try discriminate.
 pose(bill:=Stronger.forget _ _ _ _ _ _ _ _ size node credit).
 apply at_typing;rewrite Joint.components;apply and_intro.
 - exact(ApplicationCase.run G Joint.extra W R lo out a p q (codes[p;q])raw node guard(eq_reflexivity _ _)bill).
 - apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
   eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|apply here].
Qed.

Definition symmetry_rule:Generic.at_rule rich RuleGraph.symmetry.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 pose(bill:=Stronger.forget _ _ _ _ _ _ _ _ size node credit).
 assert(valid:0<length ps)by(rewrite size;cbn;lia).
 pose(cl:=Stronger.classifier _ _ _ _ _ _ _ _ 0 (a 0)(a 1)(a 4)(a 5)(a 6) size valid eq_refl credit).
 apply(ManuscriptMeasuredRules.Classifier.put _ _ _ _ _ _ _ _ (Logical.symmetry_rule _ _ _ _ _ _ _ size raw node guard bill)).
 exact(ManuscriptMeasuredRules.Classifier.grow _ _ _ _ _ _ _ _ (Ports.grow _ _ _ _ _ _ _ _ bill)(Conversion.premise G RuleGraph.symmetry a ps 0)cl).
Qed.
Definition transitivity_rule:Generic.at_rule rich RuleGraph.transitivity_rule.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 pose(bill:=Stronger.forget _ _ _ _ _ _ _ _ size node credit).
 assert(valid:0<length ps)by(rewrite size;cbn;lia).
 pose(cl:=Stronger.classifier _ _ _ _ _ _ _ _ 0 (a 0)(a 1)(a 4)(a 5)(a 7) size valid eq_refl credit).
 apply(ManuscriptMeasuredRules.Classifier.put _ _ _ _ _ _ _ _ (Logical.transitivity_rule _ _ _ _ _ _ _ size raw node guard bill)).
 exact(ManuscriptMeasuredRules.Classifier.grow _ _ _ _ _ _ _ _ (Ports.grow _ _ _ _ _ _ _ _ bill)(Conversion.premise G RuleGraph.transitivity_rule a ps 0)cl).
Qed.
Print Assumptions conversion.
Print Assumptions application.
Print Assumptions symmetry_rule.
Print Assumptions transitivity_rule.
