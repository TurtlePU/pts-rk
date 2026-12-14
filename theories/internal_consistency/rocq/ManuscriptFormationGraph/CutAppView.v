(** Decode the public frame at an actual original application/equality label.
    In beta the erased codomain cut and term contractum occupy distinct rows. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeDeductions ArithmeticTypedSourceApplicationRules
 ArithmeticSourceJudgmentFields ArithmeticCallArguments ArithmeticOffsetShiftProgram ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Definition tag (beta:bool):=if beta then RuleGraph.beta else RuleGraph.application.
Definition actions (beta mode:bool)(e w a:env)y:=
 let image:=CutSpine.act_term mode e(w 5)(w 4) in
 And(Eq(a 0)(w 0))(And(Eq(a 1)(w 1))
 (if beta then And(Eq y(ej(w 2)(w 3)(w 16)(w 18)(w 17)))
  (And(image(ap(lam(a 4)(a 6))(a 7))(w 16))(And(image(a 13)(w 18))(image(a 12)(w 17))))
 else And(Eq y(tj(w 2)(w 3)(w 16)(w 17)))(And(image(ap(a 6)(a 7))(w 16))(image(a 8)(w 17))))).
Lemma left G mode e w x z u (eq:derives G(Eq x z))(d:derives G(CutSpine.act_term mode e(w 5)(w 4)z u)):
 derives G(CutSpine.act_term mode e(w 5)(w 4)x u).
Proof. destruct mode;unfold CutSpine.act_term,ArithmeticOffsetShiftProgram.fact in *.
all:eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ eq)|apply eq_reflexivity|exact d]. Qed.
Theorem read G beta mode e w a y (src:derives G(CutFrames.syntax mode e w(RuleGraph.label(tag beta)a)y)):
 derives G(actions beta mode e w a y).
Proof.
 destruct beta;unfold CutFrames.syntax in src.
all:eapply or_elim;[exact src| |eapply or_elim;[apply here| |]].
 all:match goal with |-derives (?p::?J) _=>pose(row:=here J p);pose(eq:=and_left _ _ _ row)end.
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl GEmpty);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|exact eq]].
 -
   destruct(ArithmeticSourceJudgmentFields.ej_fields _ (a 0)(a 1)(ap(lam(a 4)(a 6))(a 7))(a 13)(a 12)(w 0)(w 1)(w 13)(w 15)(w 14)eq)as [d [ctx [subject [out ty]]]].
   pose(r:=and_right _ _ _ row);pose(values:=and_right _ _ _ r);pose(tail:=and_right _ _ _ values).
   exact(and_intro _ _ _ d(and_intro _ _ _ ctx(and_intro _ _ _ (and_left _ _ _ r)
     (and_intro _ _ _(left _ _ _ _ _ _ _ subject(and_left _ _ _ values))(and_intro _ _ _(left _ _ _ _ _ _ _ out(and_left _ _ _ tail))(left _ _ _ _ _ _ _ ty(and_right _ _ _ tail))))))).
 -
   destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ (a 0)(a 1)(ap(a 6)(a 7))(a 8)(w 0)(w 1)(w 13)(w 14)eq)as [d [ctx [subject ty]]].
   pose(r:=and_right _ _ _ row);pose(values:=and_right _ _ _ r).
   exact(and_intro _ _ _ d(and_intro _ _ _ ctx(and_intro _ _ _ (and_left _ _ _ r)
     (and_intro _ _ _(left _ _ _ _ _ _ _ subject(and_left _ _ _ values))(left _ _ _ _ _ _ _ ty(and_right _ _ _ values)))))).
Qed.
Print Assumptions read.
