(** Pay the hidden-product actions from an actual cut frame of the original
    rule. Only the two seed numerals and the root operand scope are needed. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board Hidden.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppView CutAppGuards CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row e op xs:=(fact(e 2)(Succ(e 1))op xs).
Theorem from_frame G beta (e w a:env) tape seed base Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (trace:derives G(CutFrames.traces true e w tape seed))
 (root:derives G(row e Natural[e 12;base]))(successor:derives G(row e Natural[e 15;Succ base]))
 (scope:derives G(row e Scope[base;e 16]))(fee:derives G(Le(Board.price(e 1))(e 7)))
 (old:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a))(same:derives G(Eq(a 0)(w 0)))
 (use:Hidden.consumer G beta(e 1)(e 7)a(w 5)(w 4)(Add base(w 5))Z):derives G Z.
Proof.
 pose(orig:=and_left _ _ _(and_right _ _ _ setup));pose(bank:=and_left _ _ _ setup).
 pose(current:=two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)(Board.original_number _ _ _ _ _ old)).
 pose(d:=Depth.from_frame G true e w tape seed base(a 2)setup geo trace root successor current).
 exact(Hidden.from_numbers G beta e w a tape seed base(Add base(w 5))Z geo orig(and_left _ _ _ bank)
   fee(and_left _ _ _(and_right _ _ _(and_right _ _ _ bank)))root scope trace old
   (Depth.alignment d)(Depth.cutoff d)(Depth.current d)use).
Qed.
Theorem from_layout G beta (e w a:env) tape seed y base Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (layout:derives G(CutFrames.layout true e w tape(RuleGraph.label(CutAppView.tag beta)a)y seed))
 (root:derives G(row e Natural[e 12;base]))(successor:derives G(row e Natural[e 15;Succ base]))
 (scope:derives G(row e Scope[base;e 16]))(fee:derives G(Le(Board.price(e 1))(e 7)))
 (old:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a))
 (use:Hidden.consumer G beta(e 1)(e 7)a(w 5)(w 4)(Add base(w 5))Z):derives G Z.
Proof. exact(from_frame G beta e w a tape seed base Z setup geo(and_left _ _ _ layout)root successor scope fee old
 (and_left _ _ _(CutAppView.read _ beta true _ _ _ _ (and_right _ _ _ layout)))use). Qed.
Print Assumptions from_layout.
