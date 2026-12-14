(** Invert the actual subject operation. Its predecessor and offset cases
    supply the written numeral used by the surviving destination rule. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedVariable Require Visit Selected WeakIndex.
From ManuscriptFundedStructural Require Stage Envelope.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedReplay Require Rules.
From ManuscriptErasureSubstitute Require VariableView.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticIndexBump.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.variable.
Local Abbreviation rn:=rename_term.
Section Cases.
Context (removed:Visit.selected)(survives:Visit.surviving true)(weakens:Visit.surviving false).
Theorem local:Stage.local node.
Proof.
 intros G mode e v s a ps n g tape w m Z h D pred use.
 destruct mode.
 - eapply(VariableView.cases G(e 5)(e 6)(w 5)(w 4)(a 4)(a 5)(w 16)Z(Stage.dest D)(Visit.number D)(Visit.subject D)).
   + intros J f mv lo. pose(site:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
     pose(idx:=Visit.number site).
     pose(changed:=ArithmeticSubstitutionVariableValues.below_value J _ _ _ _ _ _ _ (Stage.dest site)idx lo(Visit.subject site)).
     apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)).
     eapply(Visit.replay site _ _ _ (mv _ pred)changed idx).
     eapply(survives _ _ _ _ _ _ _ _ _ _ _ _ site).
     apply or_left,and_intro;[exact lo|apply eq_reflexivity].
   + intros J f mv hit. pose(site:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
     pose(offsets:=removed _ _ _ _ _ _ _ _ _ _ _ site hit).
     apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)).
     exact(Selected.from_offsets J _ _ _ _ _ _ _ _ (Stage.setup site)(Stage.geometry site)(Stage.fees site)
       (Stage.ready site)(Stage.fields site)(Stage.history site)(Stage.syntax site)(Stage.num site)(Stage.context_row site)
       (Stage.guard site)(Depth.crossings(Visit.decoded site))hit(Stage.children site)(and_left _ _ _ offsets)(and_right _ _ _ offsets)).
   + intros J f mv code j eq above idx. pose(site:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
     pose(nj:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ eq)(Visit.number site)).
     pose(changed:=ArithmeticSubstitutionVariableValues.above_value J _ _ _ _ _ _ _ _ (Stage.dest site)nj idx above(Visit.subject site)).
     apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)).
     eapply(Visit.replay site _ _ _ (mv _ pred)changed idx).
     eapply(survives _ _ _ _ _ _ _ _ _ _ _ _ site).
     apply or_right,and_intro;[exact above|exact(ArithmeticEquality.symmetry _ _ _ eq)].
 - pose(physical:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(Stage.geometry D)))))).
   eapply(WeakIndex.from_rows G(e 19)(e 5)(e 6)(e 20)(w 5)(w 4)(a 4)(a 5)(w 16)Z physical(Stage.dest D)(Visit.number D)(Visit.subject D)).
   intros J f code j mv offset changed idx. pose(site:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
   apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)).
   exact(Visit.replay site _ _ _ (mv _ pred)changed idx(weakens _ _ _ _ _ _ _ _ _ _ _ _ site offset)).
Qed.
Theorem rule:Rules.at_rule node.
Proof. apply Envelope.rule,Stage.positive;[intro;cbn;lia|exact local]. Qed.
End Cases.
Print Assumptions rule.
