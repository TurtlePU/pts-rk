(** Pay for the raw and six-rule receivers of the original beta clause.
    The arithmetic substitution service has to identify the value at
    the actual right-hand site of that equation. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family Occurrence.
From ManuscriptUntaggedEquality Require SourceAmbient OriginalCases PhysicalPremise PriorOccurrence PaidOccurrence StageAllocation StageModels StagePrices
 StagePacket BetaSites BetaFamily OccurrenceRows.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require SubstituteState.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation raw_width:= (it StagePrices.raw).
Local Abbreviation six_width:= (it StagePrices.result).

Definition commute := forall G e c z n b u y h a v w l r U P,
 PaidOccurrence.input G e c z -> derives G(model U P(Succ U)) -> derives G(Le(raw_width z)U) ->
 derives G(fact(e 1)(Succ(e 0)) Scope[n;u]) -> derives G(fact(e 1)(Succ(e 0)) Scope[Succ n;b]) ->
 derives G(fact(e 1)(Succ(e 0)) Substitute[Zero;u;b;y]) ->
 derives G(site(sites e)(Succ n)b h a) -> derives G(site(sites e)n u v w) ->
 derives G(site(sites e)n y l r) -> derives G(fact P(Succ U)Substitute[Zero;w;a;r]).

Lemma move G J e c z f (m:mv G J f) (slot:PaidOccurrence.input G e c z):
 PaidOccurrence.input J (act f e) (rn f c) (rn f z).
Proof.
 destruct slot as [ctx top digit rw rc sw];constructor.
 - pose proof(m _ ctx)as s;rewrite SourceAmbient.data_ren in s;exact s.
 - exact(m _ top).
 - pose proof(m _ digit)as s;unfold PaidOccurrence.before in *;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren in s;exact s.
 - exact(m _ rw).
 - exact(m _ rc).
 - exact(m _ sw).
Qed.
Lemma selected e f n t v w:site(act f(sites e))n t v w=site(sites(act f e))n t v w.
Proof. unfold site,act,sites;cbn [nth];rewrite SubstituteState.width_ren;reflexivity. Qed.
Theorem at_receiver (service:commute) G e c z n A b u y U P V H
 (slot:PaidOccurrence.input G e c z)(dst:derives G(model U P(Succ U)))
 (six:derives G(TypingProgram.model V P(Succ U)H))(room:derives G(Le(raw_width z)U))
 (price:derives G(Le(BetaSites.room U)V))
 (su:derives G(fact(e 1)(Succ(e 0))Scope[n;u]))(sb:derives G(fact(e 1)(Succ(e 0))Scope[Succ n;b]))
 (sub:derives G(fact(e 1)(Succ(e 0))Substitute[Zero;u;b;y])):
 derives G(family(sites e)V H V n(red A b u)y).
Proof.
 pose(ctx:=PaidOccurrence.ambient _ _ _ _ slot). pose(T:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ctx))).
 pose(i:=transitive _ _ _ _ (PaidOccurrence.raw_width _ _ _ _ slot)
  (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing StagePrices.raw G z)room)).
 eapply BetaFamily.realize;[exact T|exact dst|exact six|exact i|exact price|].
 intros J f h v l a w r m body arg out. rewrite selected in body,arg,out.
 pose proof(m _ su)as us;pose proof(m _ sb)as bs;pose proof(m _ sub)as cut;rewrite fact_rename in us,bs,cut.
 pose proof(m _ dst)as recv;rewrite model_rename in recv.
 pose proof(m _ room)as rw;cbn[rename_formula]in rw;rewrite ArithmeticTermTowerBounds.iterate_rename in rw.
 exact(service J (act f e) (rn f c)(rn f z)(rn f n)(rn f b)(rn f u)(rn f y)h a v w l r (rn f U)(rn f P)
  (move _ _ _ _ _ _ m slot)recv rw us bs cut body arg out).
Qed.

Theorem funded (service:commute): OriginalCases.beta.
Proof.
 intros G e c z n A b u y slot su sb sub.
 eapply(StageAllocation.open_at G z StagePrices.raw 1 (fun _=>StagePrices.result));intros J f m R H F.
 rewrite PhysicalPremise.packet_ren,ArithmeticTermTowerBounds.iterate_rename,!ArithmeticBinaryConstructors.binary_rename.
 pose (v:=rn f z). pose(p:=fun i=>nth i[raw_width v;R;six_width v;H 0]Zero).
 pose(raw:=StageModels.raw_model _ _ _ _ _ _ F). pose(six:=snd(StageModels.members _ _ _ _ _ _ F 0 ltac:(lia))).
 pose(inc:=ArithmeticTermTowerBounds.height_monotone StagePrices.raw StagePrices.result ltac:(vm_compute;lia) J v).
 pose(hi:=ArithmeticTermTowerBounds.height_monotone StagePrices.result StagePrices.storage ltac:(vm_compute;lia) J v).
 apply(StagePacket.put J _ p).
 - intros [|[|[|[|i]]]] ok;cbn[p nth];try lia.
   + exact(transitive _ _ _ _ inc hi).
   + exact(transitive _ _ _ _ (StageModels.raw_bound _ _ _ _ _ _ F)(StagePrices.table_fits J v _ inc)).
   + exact hi.
   + exact(transitive _ _ _ _ (fst(StageModels.members _ _ _ _ _ _ F 0 ltac:(lia)))(StagePrices.table_fits J v _ (reflexive _ _))).
 - apply and_intro;[exact raw|]. apply and_intro;[exact six|].
   pose proof(m _ su)as us;pose proof(m _ sb)as bs;pose proof(m _ sub)as cut;rewrite fact_rename in us,bs,cut.
   exact(at_receiver service J (act f e) (rn f c)v(rn f n)(rn f A)(rn f b)(rn f u)(rn f y) _ R _ (H 0)
     (move _ _ _ _ _ _ m slot)raw six (reflexive _ _) (StagePrices.advance J StagePrices.raw StagePrices.result 512 v ltac:(vm_compute;lia)) us bs cut).
Qed.
Print Assumptions funded.
