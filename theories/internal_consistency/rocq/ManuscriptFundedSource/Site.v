(** The local replay goal at an original typing application or beta
    equation, using exactly the children of that original occurrence. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require CutFrames CutAppGuards CutPlan CutWalk CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedSource Require Fees.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram StructuralCodes.
Local Abbreviation rn:=rename_term.
Definition consume G beta mode e v s a ps Z:=forall J f,mv G J f->
 CutPlan.plan J Frame.rel mode(act f e)(act f v)(rn f s)(CutAppGuards.tag beta)(act f a)(map(rn f)ps)->
 derives J(rename_formula f Z).
Definition at_layout beta:=forall G mode e v s a ps n g tape w m Z,
 derives G(CutBranches.setup e)->derives G(CutFrames.geometry e)->
 derives G(CutState.ready Frame.rel mode e v s)->derives G(Original.data e n g)->
 derives G(Fees.conditions e)->(forall i,i<19->derives G(Le(w i)(e 0)))->
 derives G(CutFrames.traces mode e w tape(v 6))->
 derives G(CutFrames.syntax mode e w(RuleGraph.label(CutAppGuards.tag beta)a)(v 3))->
 derives G(fact(e 6)(Succ(e 5))Natural[w 2;m])->derives G(fact(e 6)(Succ(e 5))Context[m;w 3])->
 derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a)->
 CutPlan.source_children G e v ps(RuleGraph.kids(CutAppGuards.tag beta)a)->
 consume G beta mode e v s a ps Z->derives G Z.
Definition at_ready beta:=forall G mode e v s a ps n g Z,
 derives G(CutBranches.setup e)->derives G(CutFrames.geometry e)->
 derives G(CutState.ready Frame.rel mode e v s)->derives G(Original.data e n g)->
 derives G(Fees.conditions e)->derives G(Eq(RuleGraph.label(CutAppGuards.tag beta)a)(v 1))->
 derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a)->
 CutPlan.source_children G e v ps(RuleGraph.kids(CutAppGuards.tag beta)a)->
 consume G beta mode e v s a ps Z->derives G Z.
Lemma original_ren e n g f:rename_formula f(Original.data e n g)=Original.data(act f e)(rn f n)(rn f g).
Proof. unfold Original.data;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
