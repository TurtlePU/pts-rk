(** Four six-rule widths share one original table. The first can write a
    diagonal, the next two pay for abstraction and binary application, and
    the last checks both contractions together with their transitivity. *)
From ManuscriptHitFamilies Require Rows Cuts Edges Receive.
From ManuscriptUntaggedEquality Require StageAllocation StageModels StagePrices.
From ManuscriptFixedSubstitute Require Prices.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptPassJoins Require PassErasure BetaJoin.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Definition levels i:=nth i [512;2048;3584;4226] 0.
Definition raw_width z:=it 2560 z.
Definition width z:=it 4226 z.
Definition tables G z P K:=StageAllocation.group G z 2560 P 4 levels K.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma move G J f z P K (m:moves G J f)(a:tables G z P K):
 tables J(rn f z)(rn f P)(RoundLogic.mapped(rn f) K).
Proof. exact(StageAllocation.normalize _ _ _ _ _ _ _ _ (StageModels.move_group _ _ _ _ _ _ _ _ m a)). Qed.
Lemma beta_fee G z:derives G(Le(BetaJoin.limit(Add(raw_width z)(it 3584 z)))(width z)).
Proof.
 unfold BetaJoin.limit,width. change(derives G(Le(it 640(Add(raw_width z)(it 3584 z)))(it(640+(2+3584))z))).
 rewrite (ArithmeticTermTowerBounds.iterate_add 640),(ArithmeticTermTowerBounds.iterate_add 2).
 apply ArithmeticTermTowerBounds.monotone,ArithmeticTermTowerBounds.sum_bound;
 [apply ArithmeticTermTowerBounds.height_monotone;lia|apply reflexive].
Qed.
Section Join.
Variables (G:list formula)(z V H W R P:term)(K:nat->term).
Context (v:derives G(Le V z))(w:derives G(Le W z))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (bank:tables G z P K).
Let U:=raw_width z.
Let S:=it 512 z.
Let A:=it 2048 z.
Let M:=it 3584 z.
Let X:=width z.
Let orig:=StageModels.raw_model _ _ _ _ _ _ bank.
Let at_six:=StageModels.members _ _ _ _ _ _ bank.
Let src:=snd(at_six 0 ltac:(lia)).
Let abs:=snd(at_six 1 ltac:(lia)).
Let app:=snd(at_six 2 ltac:(lia)).
Let dst:=snd(at_six 3 ltac:(lia)).
Let uw:derives G(Le(it 512 z)U):=ArithmeticTermTowerBounds.height_monotone 512 2560 ltac:(lia) G z.

Theorem from_erased n u B T w' b v0 D Y w0 d x y
 (left:derives G(Cuts.side V H W R n u B T w' b))(right:derives G(Cuts.side V H W R n v0 D Y w0 d))
 (body:Edges.edge G V H(Succ n)b d)(arg:Edges.edge G V H n w' w0)
 (lc:derives G(sub U P Zero w' b x))(rc:derives G(sub U P Zero w0 d y))
 (cx:derives G(erases X(K 3)n T x))(cy:derives G(erases X(K 3)n Y y)):
 derives G(Rows.result X X(K 3)n T Y).
Proof.
 pose(lo:=and_left _ _ _ left);pose(lb:=and_left _ _ _(and_right _ _ _ left)).
 pose(ro:=and_left _ _ _ right);pose(rb:=and_left _ _ _(and_right _ _ _ right)).
 pose(paths:=Edges.path G z V H W R U P S(K 0) v w old joint orig src uw(reflexive _ _)).
 pose(scope:=Edges.scoped G z V H W R U P v w old joint orig uw).
 eapply(Receive.package _ _ _ _ _ _ x y cx cy).
 eapply(PassErasure.families G S(K 0)A(K 1)M(K 2)X(K 3)U P n S S b d w' w0 x y src abs app dst orig).
 - exact(StagePrices.paid G false StagePrices.binder 512 2560 z ltac:(vm_compute;lia)).
 - exact(StagePrices.paid G true StagePrices.binder 512 2048 z ltac:(vm_compute;lia)).
 - exact(StagePrices.paid G false StagePrices.variable 2048 2560 z ltac:(vm_compute;lia)).
 - exact(StagePrices.paid G true StagePrices.variable 2048 3584 z ltac:(vm_compute;lia)).
 - apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply beta_fee.
 - exact(scope _ _ _ lb).
 - exact(scope _ _ _ lo).
 - exact(Edges.abstraction G z V H W R U P v w old joint orig uw _ _ _ _ _ ro rb).
 - exact(scope _ _ _ ro).
 - exact lc.
 - exact rc.
 - exact(paths _ _ _ _ lb body).
 - exact(paths _ _ _ _ lo arg).
Qed.
End Join.
Section Comparison.
Variables (G:list formula)(z V H W R P:term)(K:nat->term).
Context (v:derives G(Le V z))(w:derives G(Le W z))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (bank:tables G z P K).
Let U:=raw_width z.
Let S:=it 512 z.
Let A:=it 2048 z.
Let M:=it 3584 z.
Let X:=width z.
Let orig:=StageModels.raw_model _ _ _ _ _ _ bank.
Let at_six:=StageModels.members _ _ _ _ _ _ bank.
Let dst:=snd(at_six 3 ltac:(lia)).
Theorem compare n u B T w' b v0 D Y w0 d
 (left:derives G(Cuts.side V H W R n u B T w' b))(right:derives G(Cuts.side V H W R n v0 D Y w0 d))
 (body:Edges.edge G V H(Succ n)b d)(arg:Edges.edge G V H n w' w0):
 derives G(Rows.result X X(K 3)n T Y).
Proof.
 pose(cut:=Cuts.into G z V H W R U P X(K 3)).
 assert(cr:derives G(Le(it Prices.raw z)U))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.raw;lia).
 assert(cs:derives G(Le(it Prices.six z)X))by(apply ArithmeticTermTowerBounds.height_monotone;unfold Prices.six;lia).
 eapply(Cuts.read_pair G U P X(K 3)n w' b T w0 d Y _
  (cut _ _ _ _ _ _ v w old joint orig dst cr cs left)
  (cut _ _ _ _ _ _ v w old joint orig dst cr cs right)).
 intros J f m x y lc rc cx cy;rewrite Rows.result_ren.
 pose proof(m _ left)as l;pose proof(m _ right)as r;rewrite Cuts.side_ren in l,r.
 pose proof(m _ old)as o;rewrite model_rename in o.
 pose proof(m _ joint)as j;rewrite model_ren in j.
 unfold U,raw_width in lc,rc;rewrite ArithmeticTermTowerBounds.iterate_rename in lc,rc.
 unfold X,width in cx,cy|-*;rewrite !ArithmeticTermTowerBounds.iterate_rename in cx,cy|-*.
 eapply(from_erased J (rn f z) (rn f V)(rn f H)(rn f W)(rn f R)(rn f P)(RoundLogic.mapped(rn f)K)
  (m _ v)(m _ w)o j(move _ _ _ _ _ _ m bank));
 [exact l|exact r|exact(Edges.move _ _ _ _ _ _ _ _ m body)|exact(Edges.move _ _ _ _ _ _ _ _ m arg)|
 exact lc|exact rc|exact cx|exact cy].
Qed.
End Comparison.
Print Assumptions compare.
