(** Decode the physical parent at each of the annotated binder shapes. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeDeductions ArithmeticTypedSourceApplicationRules
 ArithmeticSourceJudgmentFields ArithmeticCallArguments ArithmeticOffsetShiftProgram ArithmeticCallSyntax.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppView.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedBinders Require Shape.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation sort:=(unary TSort).
Definition signed k:=match k with Shape.product_eq|Shape.abstraction_eq=>true|_=>false end.
Definition lhs k(a:env):=match k with Shape.product=>pi(a 4)(a 5)|Shape.abstraction=>lam(a 4)(a 6)|
 Shape.product_eq=>pi(a 4)(a 6)|Shape.abstraction_eq=>lam(a 4)(a 7)end.
Definition rhs k(a:env):=match k with Shape.product_eq=>pi(a 5)(a 7)|Shape.abstraction_eq=>lam(a 5)(a 8)|_=>Zero end.
Definition classifier k(a:env):=match k with Shape.product=>sort(a 11)|Shape.product_eq=>sort(a 13)|
 Shape.abstraction=>pi(a 4)(a 5)|Shape.abstraction_eq=>pi(a 4)(a 6)end.
Definition input k mode(e w a:env)y:=
 let image:=CutSpine.act_term mode e(w 5)(w 4) in
 And(Eq(a 0)(w 0))(And(Eq(a 1)(w 1))
 (if signed k then And(Eq y(ej(w 2)(w 3)(w 16)(w 18)(w 17)))
  (And(image(lhs k a)(w 16))(And(image(rhs k a)(w 18))(image(classifier k a)(w 17))))
 else And(Eq y(tj(w 2)(w 3)(w 16)(w 17)))(And(image(lhs k a)(w 16))(image(classifier k a)(w 17))))).
Theorem read G k mode e w a y (src:derives G(CutFrames.syntax mode e w(RuleGraph.label(Shape.rule k)a)y)):
 derives G(input k mode e w a y).
Proof.
 destruct k;unfold CutFrames.syntax in src.
 all:eapply or_elim;[exact src| |eapply or_elim;[apply here| |]].
 all:match goal with |-derives (?p::?J) _=>pose(row:=here J p);pose(eq:=and_left _ _ _ row)end.
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl GEmpty);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact eq]].
 all:try solve[apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|exact eq]].
 all:unfold input;cbn[signed].
 all:first[
 let eqs:=constr:(ArithmeticTypedSourceApplicationRules.tj_fields _ (a 0)(a 1)_ _(w 0)(w 1)(w 13)(w 14)eq)in
 destruct eqs as [d [ctx [s t]]];pose(r:=and_right _ _ _ row);pose(z:=and_right _ _ _ r);
 exact(and_intro _ _ _ d(and_intro _ _ _ ctx(and_intro _ _ _(and_left _ _ _ r)
 (and_intro _ _ _(CutAppView.left _ mode e w _ _ _ s(and_left _ _ _ z))(CutAppView.left _ mode e w _ _ _ t(and_right _ _ _ z))))))|
 let eqs:=constr:(ArithmeticSourceJudgmentFields.ej_fields _ (a 0)(a 1)_ _ _(w 0)(w 1)(w 13)(w 15)(w 14)eq) in
 destruct eqs as [d [ctx [s [u t]]]];pose(r:=and_right _ _ _ row);pose(z:=and_right _ _ _ r);pose(tail:=and_right _ _ _ z);
 exact(and_intro _ _ _ d(and_intro _ _ _ ctx(and_intro _ _ _(and_left _ _ _ r)
 (and_intro _ _ _(CutAppView.left _ mode e w _ _ _ s(and_left _ _ _ z))(and_intro _ _ _
 (CutAppView.left _ mode e w _ _ _ u(and_left _ _ _ tail))(CutAppView.left _ mode e w _ _ _ t(and_right _ _ _ tail)))))))].
Qed.
Print Assumptions read.
