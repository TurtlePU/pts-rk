(** A single original service shared by the erased cut and the signed join. *)
From ManuscriptHitFamilies Require Cuts Edges Receive Rows.
From ManuscriptUntaggedEquality Require StageAllocation StageModels StagePrices.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptErasureScope Require Six.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassJoins Require BetaJoin.
From ManuscriptSourceSix Require Import ChurchCongruence.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Definition levels i:=nth i [512;2048;2754] 0.
Definition raw_width := it 2112.
Definition width := it 2754.
Definition group G z P K:=StageAllocation.group G z 2112 P 3 levels K.
Record frame G z V H W R P K : Type := {
 six_bound : derives G(Le V z);
 raw_bound : derives G(Le W z);
 source : derives G(model W R(Succ W));
 joint : derives G(TypingProgram.model V R(Succ W)H);
 tables : group G z P K
}.
Arguments six_bound {_ _ _ _ _ _ _ _}.
Arguments raw_bound {_ _ _ _ _ _ _ _}.
Arguments source {_ _ _ _ _ _ _ _}.
Arguments joint {_ _ _ _ _ _ _ _}.
Arguments tables {_ _ _ _ _ _ _ _}.
Lemma move G J f z V H W R P K (m:moves G J f)(a:frame G z V H W R P K):
 frame J(rn f z)(rn f V)(rn f H)(rn f W)(rn f R)(rn f P)(RoundLogic.mapped(rn f)K).
Proof.
 constructor;[exact(m _ (six_bound a))|exact(m _ (raw_bound a))| | |].
 - pose proof(m _ (source a))as r;rewrite model_rename in r;exact r.
 - pose proof(m _ (joint a))as r;rewrite model_ren in r;exact r.
 - exact(StageAllocation.normalize _ _ _ _ _ _ _ _ (StageModels.move_group _ _ _ _ _ _ _ _ m(tables a))).
Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma fee G z : derives G(Le(BetaJoin.limit(Add(raw_width z)(it 2048 z)))(width z)).
Proof.
 change(derives G(Le(it 640(Add(it 2112 z)(it 2048 z)))(it(640+(2+2112))z))).
 rewrite (ArithmeticTermTowerBounds.iterate_add 640),(ArithmeticTermTowerBounds.iterate_add 2).
 apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;
 [apply reflexive|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Section At.
Variables (G:list formula)(z V H W R P:term)(K:nat->term)(a:frame G z V H W R P K).
Definition raw_model : derives G(model(raw_width z)P(Succ(raw_width z))):=StageModels.raw_model _ _ _ _ _ _(tables a).
Definition member i (h:i<3): derives G(TypingProgram.model(it(levels i)z)P(Succ(raw_width z))(K i)):=
 snd(StageModels.members _ _ _ _ _ _(tables a)i h).
Definition include_row op xs (h:derives G(fact H(Succ V)op xs)): derives G(fact(K 2)(Succ(width z))op xs):=
 AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (source a)raw_model
  (transitive _ _ _ _(raw_bound a)(ArithmeticTermTowerBounds.increasing 2112 G z))(joint a)(member 2 ltac:(lia))
  (transitive _ _ _ _(six_bound a)(ArithmeticTermTowerBounds.increasing 2754 G z))h.
Lemma application n f u l r (left:derives G(erases V H n f l))(right:derives G(erases V H n u r)):
 derives G(erases(width z)(K 2)n(TypingProgram.ap f u)(TypingProgram.ap l r)).
Proof.
 eapply(Six.application G (width z)(K 2)(raw_width z)P V n f u l r(member 2 ltac:(lia))).
 - intros [|[|[|[|[|i]]]]];cbn[Six.slots nth];first[exact(Workspace.field _ _ _ _ _ 0 left)|
    exact(Workspace.field _ _ _ _ _ 1 left)|exact(Workspace.field _ _ _ _ _ 1 right)|
    exact(Workspace.field _ _ _ _ _ 2 left)|exact(Workspace.field _ _ _ _ _ 2 right)|destruct i;apply zero].
 - eapply transitive;[apply ArithmeticTermTowerBounds.monotone,(six_bound a)|].
   apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply include_row,left.
 - apply include_row,right.
Qed.
End At.
Print Assumptions application.
