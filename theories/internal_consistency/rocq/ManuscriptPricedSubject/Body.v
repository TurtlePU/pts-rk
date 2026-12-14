(** The actual full Substitute row supplies the erased cut and its output
    Code. The two lifted child keys are composed before appending beta. *)
From ManuscriptPricedSubject Require Result Prefix Finish.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptHitSubject Require Window.
From ManuscriptHitFamilies Require Cuts Edges.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites Answer AnswerViews.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation Q:=Double.ceiling.
Local Abbreviation rn:=rename_term. Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation dum:=TypingProgram.dummy. Local Abbreviation le G a b:=(derives G(Le a b)).
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma output_ren d h f:rn f(Prefix.output d h)=Prefix.output(rn f d)(rn f h). Proof. reflexivity. Qed.
Lemma from_body G z V H W R P K (world:Window.frame G z V H W R P K) n f u x l r v a b ev eb ef eu d h
 (D:le G d z)(H0:le G h z)(op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)(lam dum eb)))(val':derives G(erases V H n v ev))
 (body:derives G(erases V H(Succ n)b eb))(left:derives G(SignedRows.row V H n ef l(lam dum eb)))
 (right:derives G(SignedRows.row V H n eu r ev))(cut:derives G(sub W R Zero v b x))
 (r0:le G r(Q d))(fn0:le G(lam dum eb)(Q d))(v0:le G ev(Q d))(ef0:le G ef(Q h))(eu0:le G eu(Q h)):
 derives G(Result.result(Window.width z)(K 2)n(ap f u)(ap l r)x(Prefix.output d h)).
Proof.
 pose(out:=Window.member _ _ _ _ _ _ _ _ world 2 ltac:(lia));pose(mid:=Window.member _ _ _ _ _ _ _ _ world 1 ltac:(lia)).
 pose(orig:=Window.raw_model _ _ _ _ _ _ _ _ world).
 pose(side:=and_intro _ _ _ val'(and_intro _ _ _ body cut)).
 assert(room:le G(it Prices.six z)(Window.width z))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.six;lia).
 pose(t:=Cuts.into G z V H W R (Window.raw_width z)P (Window.width z)(K 2) n v b x ev eb
  (Window.six_bound world)(Window.raw_bound world)(Window.source world)(Window.joint world)orig out(reflexive _ _)room side).
 pose(sc:=Edges.scoped G z V H W R (Window.raw_width z)P (Window.six_bound world)(Window.raw_bound world)
  (Window.source world)(Window.joint world)orig(ArithmeticTermTowerBounds.height_monotone 512 2112 ltac:(lia) G z)).
 pose(prefix:=Prefix.selected G z V H W R P K world n l(lam dum eb)r ev ef eu d h D H0(sc _ _ _ arg)(sc _ _ _ fn)left right r0 fn0 ef0 eu0).
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n dum eb orig(sc _ _ _ fn)).
 pose(start:=Window.application _ _ _ _ _ _ _ _ world _ _ _ _ _ op arg).
 assert(b0:le G eb(Q d)).
 { eapply transitive;[|exact fn0]. eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 eapply Answer.read;[exact t|];intros J j y mv actual code.
 rewrite Result.result_ren,output_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ start)as start';rewrite erases_ren in start';unfold TypingProgram.ap in start';rewrite !ArithmeticBinaryConstructors.binary_rename in start'.
 apply(Result.put _ _ _ _ _ _ _ _ y start' code).
 pose proof(mv _ prefix)as pre; rewrite Endpoint.answer_ren,!ArithmeticBinaryConstructors.binary_rename in pre.
 pose proof(mv _ mid)as m1;pose proof(mv _ out)as o1;rewrite model_ren in m1,o1.
 pose proof(mv _ orig)as raw;rewrite model_rename in raw.
 pose proof(mv _ (Window.fee G z))as fee;cbn [rename_formula]in fee.
 unfold BetaJoin.limit in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(mv _ (and_left _ _ _ parts))as ann;pose proof(mv _ (and_right _ _ _ parts))as bod;pose proof(mv _ (sc _ _ _ val'))as operand;
 rewrite fact_rename in ann,bod,operand.
 exact(Finish.append J (rn j(it 2048 z))(rn j(K 1))(rn j(Window.width z))(rn j(K 2))(rn j(Window.raw_width z))(rn j P)
  (rn j n)(ap(rn j l)(rn j r))(rn j eb)(rn j ev)y(rn j d)(rn j h)m1 o1 raw
  (mv _ (ArithmeticTermTowerBounds.height_monotone 2048 2754 ltac:(lia) G z))fee ann bod operand actual(mv _ b0)(mv _ v0)pre).
Qed.
Print Assumptions from_body.
