From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticTypedSourceApplicationRules.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppView.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Ltac split_syntax src:=eapply or_elim;[exact src| |eapply or_elim;[apply here| |]];
 match goal with |-derives (?p::?J) _=>pose(row:=here J p);pose(eq:=and_left _ _ _ row)end.
Local Ltac clash a b:=apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ a b);[discriminate|eassumption].
Theorem context G mode e w d D y(src:derives G(CutFrames.syntax mode e w(cj d D)y)):
 derives G(And(Eq d(w 0))(And(Eq D(w 1))(Eq y(cj(w 2)(w 3))))).
Proof. unfold CutFrames.syntax in src;split_syntax src;[|clash GEmpty CVar|clash GEmpty ERefl].
 pose(fields:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 exact(and_intro _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ fields)
  (and_intro _ _ _(ArithmeticPairDeductions.second _ _ _ _ _ fields)(and_right _ _ _ row))).
Qed.
Theorem typed G mode e w d D t A y(src:derives G(CutFrames.syntax mode e w(tj d D t A)y)):
 derives G(And(Eq d(w 0))(And(Eq D(w 1))(And(Eq y(tj(w 2)(w 3)(w 16)(w 17)))
 (And(image mode e w t(w 16))(image mode e w A(w 17)))))).
Proof. unfold CutFrames.syntax in src;split_syntax src;[clash CVar GEmpty| |clash CVar ERefl].
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [dep [ctx [tm ty]]].
 pose(r:=and_right _ _ _ row);pose(v:=and_right _ _ _ r).
 exact(and_intro _ _ _ dep(and_intro _ _ _ ctx(and_intro _ _ _ (and_left _ _ _ r)(and_intro _ _ _
 (CutAppView.left _ _ _ _ _ _ _ tm(and_left _ _ _ v))(CutAppView.left _ _ _ _ _ _ _ ty(and_right _ _ _ v)))))).
Qed.
Theorem signed G mode e w d D t u A y(src:derives G(CutFrames.syntax mode e w(ej d D t u A)y)):
 derives G(And(Eq d(w 0))(And(Eq D(w 1))(And(Eq y(ej(w 2)(w 3)(w 16)(w 18)(w 17)))
 (And(image mode e w t(w 16))(And(image mode e w u(w 18))(image mode e w A(w 17))))))).
Proof. unfold CutFrames.syntax in src;split_syntax src;[clash ERefl GEmpty|clash ERefl CVar|].
 destruct(ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ eq)as [dep [ctx [tm [right ty]]]].
 pose(r:=and_right _ _ _ row);pose(v:=and_right _ _ _ r);pose(tail:=and_right _ _ _ v).
 exact(and_intro _ _ _ dep(and_intro _ _ _ ctx(and_intro _ _ _(and_left _ _ _ r)(and_intro _ _ _
 (CutAppView.left _ _ _ _ _ _ _ tm(and_left _ _ _ v))(and_intro _ _ _
 (CutAppView.left _ _ _ _ _ _ _ right(and_left _ _ _ tail))(CutAppView.left _ _ _ _ _ _ _ ty(and_right _ _ _ tail))))))).
Qed.
Print Assumptions signed.
