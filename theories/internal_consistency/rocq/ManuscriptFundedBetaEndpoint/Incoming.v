(** The local source inputs and their transport through bounded witness openings. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutWalk CutBranches RuleGraph CutClause.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedDepth Require Depth.
From ManuscriptCutScope Require Tip.
From ManuscriptCutOffset Require Bank Allocate.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rule:=RuleGraph.beta.
Definition fees(e:env):=And(Le(it 1024(e 1))(e 7))(And(Le(it 1024(e 7))(e 5))(Eq(e 19)(Bank.images(e 1)))).
Definition value mode (w a:env)n:=Depth.target mode w n(a 2).
Definition layout mode (e v w a:env) tape:=CutFrames.layout mode e w tape(RuleGraph.label rule a)(v 3)(v 6).
Definition use G mode e v s a ps Z:=forall J f,mv G J f->
 CutPlan.plan J Frame.rel mode(act f e)(act f v)(rn f s)rule(act f a)(map(rn f)ps)->derives J(rename_formula f Z).
Record input G mode e v s a ps n g tape w:=Input {
 setup:derives G(CutBranches.setup e); geometry:derives G(CutFrames.geometry e);
 ready:derives G(CutState.ready Frame.rel mode e v s); original:derives G(Original.data e n g);
 room:derives G(fees e); fields:forall i,i<19->derives G(Le(w i)(e 0));
 live:derives G(layout mode e v w a tape);
 number:derives G(fact(e 6)(Succ(e 5))Natural[w 2;value mode w a n]);
 context_row:derives G(fact(e 6)(Succ(e 5))Context[value mode w a n;w 3]);
 guard:derives G(RuleGraph.guard(e 1)(e 2)rule a);
 kids:CutPlan.source_children G e v ps(RuleGraph.kids rule a)
}.
Lemma value_ren mode w a n f:rn f(value mode w a n)=value mode(act f w)(act f a)(rn f n).
Proof. destruct mode;reflexivity. Qed.
Lemma fees_ren e f:rename_formula f(fees e)=fees(act f e).
Proof. unfold fees;cbn [rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename,Allocate.images_ren;reflexivity. Qed.
Lemma original_ren e n g f:rename_formula f(Original.data e n g)=Original.data(act f e)(rn f n)(rn f g).
Proof. unfold Original.data;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma layout_ren mode e v w a tape f:rename_formula f(layout mode e v w a tape)=layout mode(act f e)(act f v)(act f w)(act f a)(rn f tape).
Proof. unfold layout;rewrite <-(CutFrames.packet mode e w tape(RuleGraph.label rule a)(v 3)(v 6)),
 RoundLogic.call_ren,map_app;cbn[map];rewrite CutClause.label_ren;unfold front;rewrite map_map;apply CutFrames.packet. Qed.
Theorem move G J f mode e v s a ps n g tape w (m:mv G J f)(in0:input G mode e v s a ps n g tape w):
 input J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w).
Proof. destruct in0 as [raw geo state root fee fit ly num ctx old children];constructor.
 - pose proof(m _ raw)as a0;rewrite CutBranches.setup_ren in a0;exact a0.
 - pose proof(m _ geo)as a0;rewrite Tip.geometry_ren in a0;exact a0.
 - exact(CutBranches.moved _ _ _ _ _ _ _ _ m state).
 - pose proof(m _ root)as a0;rewrite original_ren in a0;exact a0.
 - pose proof(m _ fee)as a0;rewrite fees_ren in a0;exact a0.
 - intros i h;exact(m _ (fit i h)).
 - pose proof(m _ ly)as a0;rewrite layout_ren in a0;exact a0.
 - pose proof(m _ num)as a0;rewrite fact_rename in a0;cbn [map]in a0;rewrite value_ren in a0;exact a0.
 - pose proof(m _ ctx)as a0;rewrite fact_rename in a0;cbn [map]in a0;rewrite value_ren in a0;exact a0.
 - pose proof(m _ old)as a0;rewrite (Tip.guard_ren true)in a0;exact a0.
 - rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m children).
Qed.
Definition next G J f mode e v s a ps Z (m:mv G J f)(out:use G mode e v s a ps Z):
 use J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rename_formula f Z).
Proof. intros K l p plan;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 apply(out K _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m p));exact(Across.twice _ _ _ _ _ _ true _ _ f l plan). Qed.
