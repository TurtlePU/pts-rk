(** Fixed receivers for shifting a signed product projection and opening
    both codomains. The raw and six codes exported by the final group
    retain the bounds of their constructors. *)
From Stdlib Require Import List Lia.
From AgreementIntegration Require AgreementProjectedRows AgreementOpeningFrame AgreementOpenAbstraction.
From ManuscriptUntaggedEquality Require ProjectionPrices ProjectionModels StagePrices StageModels StageAllocation.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Allocated ShiftFrame Schedule.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation base:=ProjectionPrices.projected.
Local Abbreviation shifted:=ProjectionPrices.shifted.
Local Abbreviation raw:=ProjectionPrices.graft_raw.
Local Abbreviation apps:=ProjectionPrices.graft_six.
Local Abbreviation last:=ProjectionPrices.opened.
Definition levels i:=match i with 0=>shifted |1=>apps|_=>last end.
Definition shift p z M X T L:=Schedule.params(p 11)(p 12)(p 6)(p 7)(it base z)M X(it shifted z)T(it shifted z)L.
Definition params z M X T L D K i:=nth i[Schedule.middle(it base z);M;Schedule.shifts(it base z);X;
 it shifted z;T;it shifted z;L;it raw z;D;K 0;it apps z;K 1;it last z;K 2]Zero.
Lemma shift_room G z:derives G(Le(Schedule.receiver(it base z))(it shifted z)).
Proof.
 exact(transitive _ _ _ _ (and_left _ _ _ (Schedule.heights G (it base z)))
  (StagePrices.advance G base shifted 576 z ltac:(vm_compute;lia))).
Qed.
Theorem setup G p z M X T L (models:AgreementProjectedRows.supply G p)
 (v:derives G(Le(p 11)(it base z)))(w:derives G(Le(p 6)(it base z)))
 (m:derives G(model(Schedule.middle(it base z))M(Succ(Schedule.middle(it base z)))))
 (x:derives G(model(Schedule.shifts(it base z))X(Succ(Schedule.shifts(it base z)))))
 (group:StageAllocation.group G z shifted T 1 (fun _=>shifted) L):
 derives G(ShiftFrame.setup(shift p z M X T (L 0))).
Proof.
 apply Schedule.ready;[exact v|exact w|exact(shift_room G z)|exact(shift_room G z)|].
 exact(and_intro _ _ _ (AgreementProjectedRows.final _ _ models)
 (and_intro _ _ _ (AgreementProjectedRows.large _ _ models)(and_intro _ _ _ m(and_intro _ _ _ x
 (and_intro _ _ _ (StageModels.raw_model _ _ _ _ _ _ group)(snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia)))))))).
Qed.
Theorem assemble G p z M X T L D K
 (shifted_setup:derives G(ShiftFrame.setup(shift p z M X T L)))(price:derives G(Le(p 9)(it apps z)))
 (group:StageAllocation.group G z raw D 3 levels K):
 AgreementOpeningFrame.opening G p(params z M X T L D K).
Proof.
 constructor.
 - exact shifted_setup.
 - exact(StageModels.raw_model _ _ _ _ _ _ group).
 - exact(snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 - exact(snd(StageModels.members _ _ _ _ _ _ group 1 ltac:(lia))).
 - exact(snd(StageModels.members _ _ _ _ _ _ group 2 ltac:(lia))).
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - exact price.
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - exact(transitive _ _ _ _ (ProjectionPrices.fresh G false(it shifted z))
    (StagePrices.advance G shifted raw 512 z ltac:(vm_compute;lia))).
 - exact(transitive _ _ _ _ (ProjectionPrices.fresh G true(it shifted z))
    (StagePrices.advance G shifted apps 1536 z ltac:(vm_compute;lia))).
 - unfold params;cbn[nth];rewrite ProjectionPrices.tiers;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions assemble.

Theorem allocate G p z Z (models:AgreementProjectedRows.supply G p)
 (v:derives G(Le(p 11)(it base z)))(w:derives G(Le(p 6)(it base z)))
 (price:derives G(Le(p 9)(it apps z)))
 (use:forall J f M X T L D K, mv G J f ->
  AgreementOpeningFrame.opening J (fun i=>rn f(p i))(params(rn f z) M X T L D K) ->
  derives J(Le D(Supply.price(it raw(rn f z)))) ->
  derives J(Le(K 2)(Supply.price(it last(rn f z)))) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(StageAllocation.open_at G z raw 3 levels);intros I f m D K final.
 eapply(StageAllocation.open_at I (rn f z) shifted 1 (fun _=>shifted));intros J g u T L first.
 eapply(Allocated.scratch J (Schedule.middle(it base(rn g(rn f z))))
   (Schedule.shifts(it base(rn g(rn f z)))));intros A h t M X mid lifts.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose(gh:=Supply.join _ _ _ _ _ u t).
 pose(all:=Supply.join _ _ _ _ _ m gh).
 pose(final':=StageAllocation.normalize A (rn f z) _ raw (rn (fun i=>h(g i)) D) 3 levels
   (RoundLogic.mapped (rn (fun i=>h(g i))) K) (StageModels.move_group _ _ _ _ _ _ _ _ gh final)).
 pose(first':=StageAllocation.normalize A (rn g(rn f z)) h shifted (rn h T) 1 (fun _=>shifted)
   (RoundLogic.mapped (rn h) L) (StageModels.move_group _ _ _ _ _ _ _ _ t first)).
 rewrite !rename_term_comp in final',first'.
 unfold Schedule.shifts,Schedule.middle in mid,lifts.
 rewrite !ArithmeticTermTowerBounds.iterate_rename,!rename_term_comp in mid,lifts.
 repeat rewrite rename_term_comp in mid.
 repeat first [rewrite ArithmeticTermTowerBounds.iterate_rename in lifts|rewrite rename_term_comp in lifts].
 repeat rewrite rename_term_comp in first'.
 pose proof(all _ v)as av;pose proof(all _ w)as aw;pose proof(all _ price)as ap.
 cbn[rename_formula] in av,aw,ap;rewrite ArithmeticTermTowerBounds.iterate_rename in av,aw,ap.
 apply(use A _ M X (rn h T)(rn h(L 0)) (rn (fun i=>h(g i)) D)
   (RoundLogic.mapped (rn (fun i=>h(g i))) K) all).
 - eapply assemble;[|exact ap|exact final'].
   exact(setup _ _ _ _ _ _ _ (AgreementProjectedRows.move _ _ _ _ all models) av aw mid lifts first').
 - exact(StageModels.raw_bound _ _ _ _ _ _ final').
 - exact(fst(StageModels.members _ _ _ _ _ _ final' 2 ltac:(lia))).
Qed.
Print Assumptions allocate.

(** Both source widths are the previous digit. The projected domain and
    opened codomain expose independently reusable raw and six models. *)
Lemma stored G z n (fits:n<=last):derives G(Le(Supply.price(it n z))(it ProjectionPrices.storage z)).
Proof.
 pose(fee:=ArithmeticTermTowerBounds.expression_bound(Supply.price(Var 0))G(fun _=>it n z)
  (it last z)(fun _=>ArithmeticTermTowerBounds.height_monotone _ _ fits G z)).
 exact(transitive _ _ _ _ fee(StagePrices.advance G last ProjectionPrices.storage
  (ArithmeticTermTowerBounds.height(Supply.price(Var 0)))z ltac:(vm_compute;lia))).
Qed.
Theorem for_comparison G z Z
 (use:forall J f p q, mv G J f ->
  p 0=rn f z -> p 2=rn f z ->
  AgreementProjectedRows.supply J p -> AgreementOpeningFrame.opening J p q ->
  (forall i, i<8 -> derives J(Le (nth i [p 6;p 7;p 11;p 12;q 8;q 9;q 13;q 14] Zero)
    (it ProjectionPrices.storage(rn f z)))) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(ProjectionModels.allocate G z);intros I f R H S P K m models pc kc.
 pose(pre:=ProjectionModels.params(rn f z)R H S P K).
 eapply(allocate I pre (rn f z) _ models).
 - apply reflexive.
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - intros J g M X T L D N u opening dc nc;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(join:=Supply.join _ _ _ _ _ m u).
   apply(use J _ (fun i=>rn g(pre i))(params(rn g(rn f z))M X T L D N)join).
   + apply rename_term_comp.
   + apply rename_term_comp.
   + exact(AgreementProjectedRows.move _ _ _ _ u models).
   + exact opening.
   + rewrite <-(rename_term_comp z g f).
     pose proof(u _ pc)as pc';pose proof(u _ kc)as kc'.
     change (derives J(Le(rn g P)(Supply.price(rn g(it ProjectionPrices.large(rn f z)))))) in pc'.
     change (derives J(Le(rn g(K 2))(Supply.price(rn g(it base(rn f z)))))) in kc'.
     rewrite ArithmeticTermTowerBounds.iterate_rename in pc',kc'.
     intros [|[|[|[|[|[|[|[|i]]]]]]]] member;try lia.
     all:unfold pre,ProjectionModels.params,params;cbn[nth];rewrite ?ArithmeticTermTowerBounds.iterate_rename.
     all:first[solve[apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]|
       eapply transitive;[first[exact pc'|exact kc'|exact dc|exact nc]|apply stored;vm_compute;lia]].
Qed.
Print Assumptions for_comparison.
