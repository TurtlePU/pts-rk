(** Lift the child's signed proof under the literal erased lambda and
    recover that selected key in the caller's six table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPricedLift Require Endpoint Profile Packet.
From ManuscriptPricedJoin Require Family.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptOuterNodes Require ErasedLambda.
From ManuscriptUntaggedEquality Require StagePrices StageAllocation SourceRoom.
From ManuscriptHitSubject Require Window.
From AgreementIntegration Require AgreementRebase.
From ManuscriptPricedSubject Require Compact.
From ManuscriptCompactGuards Require Guards.
From ManuscriptOuterNodes Require Price.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition cap h:=Profile.limit Price.side h.
Lemma scratch G z W R V H P K n s t e h (world:Window.frame G z V H W R P K)
 (row:derives G(SignedRows.row V H(Succ n)e s t))(key:le G e(Double.ceiling h)):
 derives G(Endpoint.answer(it 2048 z)(K 1)n(cap h)(lam dummy s)(lam dummy t)).
Proof.
 pose(orig:=Window.raw_model _ _ _ _ _ _ _ _ world).
 pose(src:=Window.member _ _ _ _ _ _ _ _ world 0 ltac:(lia)).
 pose(dst:=Window.member _ _ _ _ _ _ _ _ world 1 ltac:(lia)).
 pose(s0:=ArithmeticTermTowerBounds.increasing 512 G z).
 pose(base:=StagePrices.paid G false StagePrices.binder 512 2112 z ltac:(cbn;lia)).
 pose(shell:=StagePrices.paid G true StagePrices.binder 512 2048 z ltac:(cbn;lia)).
 pose(copy:=AgreementRebase.store G W R V H(Window.raw_width z)P(it 512 z)(K 0)Tree _
  (Window.source world)orig(transitive _ _ _ _ (Window.raw_bound world)(ArithmeticTermTowerBounds.increasing 2112 G z))
  (Window.joint world)src(transitive _ _ _ _ (Window.six_bound world)s0)row).
 pose(depth:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(Workspace.field _ _ _ _ _ 0 row))
   (transitive _ _ _ _ (Window.six_bound world)s0)).
 pose(sc:=ErasedLambda.dummy_scope G (Window.raw_width z)P(it 512 z)n orig depth base
  (transitive _ _ _ _ (SourceRoom.scope_digits _ z)(ArithmeticTermTowerBounds.height_monotone 21 2112 ltac:(lia) G z))).
 exact(Endpoint.lift G Packet.body(it 512 z)(K 0)P(Window.raw_width z)(it 2048 z)(K 1)dummy n e s t Price.side h
   src dst orig(ArithmeticTermTowerBounds.height_monotone 512 2048 ltac:(lia)G z)base shell sc copy(Family.annotation G Zero)key).
Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem run G W R V H B n s t e h
 (orig:derives G(raw W R))(joint:derives G(six V H W R))
 (row:derives G(SignedRows.row V H(Succ n)e s t))(price:le G e(Double.ceiling h))
 (ru:le G(Guards.width B)W)(rv:le G(Guards.width B)V)(depth:le G n B)(bill:le G(cap h)B):
 derives G(Endpoint.answer V H n(cap h)(lam dummy s)(lam dummy t)).
Proof.
 pose(z:=Add W V).
 eapply(StageAllocation.open_at G z 2112 3 Window.levels);intros J f mv P K group.
 pose proof(mv _ orig)as ro;rewrite model_rename in ro.
 pose proof(mv _ joint)as ty;rewrite model_ren in ty.
 assert(world:Window.frame J(rn f z)(rn f V)(rn f H)(rn f W)(rn f R)P K).
 { constructor;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right|exact ro|exact ty|exact group]. }
 pose proof(mv _ row)as path;unfold SignedRows.row in path;rewrite fact_rename in path.
 pose(res:=scratch _ _ _ _ _ _ _ _ (rn f n)(rn f s)(rn f t)(rn f e)(rn f h)world path(mv _ price)).
 rewrite Endpoint.answer_ren;unfold lam;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ ru)as w;pose proof(mv _ rv)as v;cbn [rename_formula]in w,v;
 unfold Guards.width in w,v;rewrite ArithmeticTermTowerBounds.iterate_rename in w,v.
 exact(Compact.signed _ _ _ _ _ _ _ _ _ (rn f B)_ _ _ _ (Window.raw_model _ _ _ _ _ _ _ _ world)
  (Window.member _ _ _ _ _ _ _ _ world 1 ltac:(lia))ro ty w v(mv _ depth)(mv _ bill)res).
Qed.
Print Assumptions run.
