(** Price the dependent result by the two original proof slots. Product
    generation supplies the measured family and its actual successor depth. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutApplication CutCodomain CutFrames CutAppBase CutCollect Application MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Slot Replay Dispatch.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticNaturalFunctionality ArithmeticClauseInvariant ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Theorem from_digits G W R V H Q S b U K (a:env) g p q
 (c:=MeasuredGraft.digit(RuleGraph.label RuleGraph.application a)(RuleGraph.key RuleGraph.application a)[p;q])
 (base:=CutApplication.fixed W R V H Q S b c U K)
 (others:Dispatch.remaining)(raw:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available base))
 (fees:derives G(Fees.conditions base))(offset:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (operator:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(binary TPi(a 4)(a 5))(unary TSort g))p))
 (operand:derives G(row W R Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W)(and_left _ _ _ fees)).
 pose(space:=and_right _ _ _(and_right _ _ _ fund)).
 pose(wq:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(and_left _ _ _ space))).
 pose(dq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)(and_left _ _ _(and_right _ _ _ space))).
 eapply(Application.cut_input G W R W R V H(a 0)(a 1)(a 4)(a 5)g(a 7)p q _ _ c _ raw raw
  (and_left _ _ _(and_right _ _ _ fund))dq(eq_reflexivity _ _)operator operand).
 intros J f w h move forms measured below arg_height charge;rewrite CutApplication.result_ren.
 pose proof(move _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(move _ raw)as src;rewrite model_rename in src.
 pose proof(move _ fund)as funding;unfold base in funding;rewrite CutApplication.fixed_resources in funding.
 pose proof(move _ fees)as bill;rewrite Fees.moved in bill.
 pose proof(move _ offset)as off;rewrite ArithmeticOffsetShiftProgram.model_rename in off.
 pose proof(move _ operand)as arg;rewrite fact_rename in arg;cbn [map]in arg;rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg.
 set(e:=CutCodomain.window(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
   (rn f q)(rn f(a 0))(rn f(a 1))(rn f(a 4))(w 0)(rn f(a 7))(rn f(a 5))(w 3)(rn f U)(rn f K)).
 pose(entry:=Slot.entry J(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
   (rn f q)(act f a)w(rn f U)(rn f K)(rn f p)src gd forms).
 pose(cut:=and_right _ _ _(and_right _ _ _(and_right _ _ _(Slot.old _ _ _ _ gd)))).
 unfold ProductRows.data in forms;cbn[ArithmeticClauseInvariant.formulas]in forms.
 pose(tail:=and_right _ _ _(and_right _ _ _(and_right _ _ _ forms))).
 pose(grade:=Workspace.field _ _ _ _ _ 0(and_left _ _ _ tail)).
 pose(family:=and_left _ _ _(and_right _ _ _(and_right _ _ _ tail))).
 assert(geo:derives J(CutFrames.geometry e)).
 { apply and_intro;[exact(CutAppBase.root _ e _ _ arg family(move _ width))|].
   do 3(apply and_intro;[apply eq_reflexivity|]);exact(and_intro _ _ _ (move _ width)off). }
 pose(paid:=transitive _ _ _ _ (CutCodomain.fee J(rn f q)h)charge).
 eapply(CutApplication.keep _ _ _ _ _ _ _ _ _ _ _ _ grade paid).
 exact(Replay.from_data J(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)
  (rn f q)(rn f(a 0))(rn f(a 1))(rn f(a 4))(w 0)(rn f(a 7))(rn f(a 5))(w 3)(rn f U)(rn f K)
  (w 7)h(rn f(a 8))others src funding bill arg family measured paid (w 1)(w 5) geo entry cut).
Qed.
Print Assumptions from_digits.
