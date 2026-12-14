(** Allocate all three receiver tables and read the measured family at
    the diagonal source height c. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceTreeViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedBoard Require Board.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedSource Require Fees Site.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutCodomain CutCollect CutBranches MeasuredRow RuleGraph.
From ManuscriptFundedReplay Require Dispatch Replay.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tree W R c j:=(fact R(Succ W)Tree[c;j]).
Definition measured(e:env)y c:=MeasuredRow.pack(e 5)(e 6)(e 3)(e 4)(CutCodomain.dest e y)c.

Theorem from_application G W R q d D A ds u B g c n f y i vi g0 max mx Z
 (cap:=CutCodomain.root_cost q c)(e:=Board.window W R cap q d D A ds u B g Zero Zero Zero)
 (rest:Dispatch.remaining)(raw:derives G(model W R(Succ W)))
 (operand:derives G(tree W R q(tj d D u A)))(family:derives G(tree W R c(Board.label ds D A B g)))
 (application:derives G(RuleGraph.guard W R RuleGraph.application(Original.app e n f y)))
 (formation:derives G(RuleGraph.guard W R RuleGraph.product(Original.product e n i vi g0 max mx)))
 (use:forall J j,mv G J j->forall S H K,
   let receiver:=Board.window(rn j W)(rn j R)(rn j cap)(rn j q)(rn j d)(rn j D)(rn j A)(rn j ds)(rn j u)(rn j B)(rn j g)S H K in
   Board.ready J receiver(rn j c)->derives J(measured receiver(rn j y)(rn j cap))->derives J(rename_formula j Z)):
 derives G Z.
Proof.
 pose(root:=Original.from_guards G e n f y i vi g0 max mx application formation).
 eapply(Board.at_source G W R cap q d D A ds u B g c Z raw operand family).
 intros J j m S H K board;apply(use J j m S H K board).
 set(receiver:=Board.window(rn j W)(rn j R)(rn j cap)(rn j q)(rn j d)(rn j D)(rn j A)(rn j ds)(rn j u)(rn j B)(rn j g)S H K).
 pose(safe:=Board.setup _ _ _ board).
 pose(fees:=and_intro _ _ _ (Board.syntax_floor _ _ _ board)
   (and_intro _ _ _ (Board.raw_floor _ _ _ board)(Board.offset_width _ _ _ board))).
 pose proof(m _ operand)as op;rewrite fact_rename in op;cbn [map rename_term]in op;rewrite ArithmeticTypedSourceTreeViews.tj_rename in op.
 pose proof(m _ family)as fam;rewrite fact_rename in fam;cbn [map rename_term]in fam;rewrite Board.label_ren in fam.
 pose proof(m _ (and_left _ _ _ root))as data;rewrite Site.original_ren in data.
 pose proof(m _ (and_right _ _ _ root))as cut;rewrite fact_rename in cut.
 apply(Replay.from_data J(rn j W)(rn j R)(receiver 3)H(receiver 5)S(receiver 7)(rn j cap)(rn j q)(rn j d)(rn j D)(rn j A)(rn j ds)
   (rn j u)(rn j B)(rn j g)(receiver 19)K(rn j c)(rn j c)(rn j y)rest
   (and_left _ _ _(and_right _ _ _ safe))(and_left _ _ _ safe)fees op fam(Board.measured _ _ _ board)
   (reflexive _ _)(rn j n)(rn j g0)(Board.geometry _ _ _ board)data cut).
Qed.
Print Assumptions from_application.
