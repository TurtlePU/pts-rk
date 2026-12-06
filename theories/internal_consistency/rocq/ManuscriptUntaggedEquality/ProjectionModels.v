(** Allocate the product and universe selector models over a shared input
    digit. Every selector uses this one group of original and six tables. *)
From Stdlib Require Import List Lia.
From AgreementIntegration Require AgreementProjectedRows AgreementSelectorPath AgreementChurchSelector.
From ManuscriptUntaggedEquality Require ProjectionPrices StagePrices StageModels StageAllocation SourceRoom.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedShift Require Allocated.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticRawSubstitutionModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sm:=ProjectionPrices.small.
Local Abbreviation lg:=ProjectionPrices.large.
Local Abbreviation cmp:=ProjectionPrices.compared.
Local Abbreviation out:=ProjectionPrices.projected.
Definition levels i:=match i with 0=>0|1=>cmp|_=>out end.
Definition params z R H S P K i:=nth i[z;H;z;R;it sm z;S;it lg z;P;K 0;it cmp z;K 1;it out z;K 2]Zero.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Theorem assemble G z R H S P K
 (src:derives G(raw z R))(old:derives G(six z H z R))(mid:derives G(raw(it sm z)S))
 (large:StageAllocation.group G z lg P 3 levels K):AgreementProjectedRows.supply G (params z R H S P K).
Proof.
 constructor.
 - exact old.
 - exact src.
 - exact mid.
 - exact(StageModels.raw_model _ _ _ _ _ _ large).
 - exact(snd(StageModels.members _ _ _ _ _ _ large 0 ltac:(lia))).
 - exact(snd(StageModels.members _ _ _ _ _ _ large 1 ltac:(lia))).
 - exact(snd(StageModels.members _ _ _ _ _ _ large 2 ltac:(lia))).
 - apply ArithmeticTermTowerBounds.increasing.
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - exact(StagePrices.local_price G false StagePrices.variable z).
 - eapply transitive;[apply SourceRoom.scope_digits|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 - exact(ProjectionPrices.substitution G z).
 - unfold params;cbn[nth];rewrite ProjectionPrices.tiers;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - apply ArithmeticTermTowerBounds.increasing.
 - intro f;exact(transitive _ _ _ _ (ProjectionPrices.selector G false f z)
     (ArithmeticTermTowerBounds.height_monotone 512 lg ltac:(vm_compute;lia) G z)).
 - intro f;exact(transitive _ _ _ _ (ProjectionPrices.selector G true f z)
     (ArithmeticTermTowerBounds.height_monotone 1536 cmp ltac:(vm_compute;lia) G z)).
 - unfold params;cbn[nth];rewrite ProjectionPrices.tiers;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.

Theorem at_source G z R H Z (src:derives G(raw z R))(old:derives G(six z H z R))
 (use:forall J f S P K,mv G J f -> AgreementProjectedRows.supply J (params(rn f z)(rn f R)(rn f H)S P K) ->
  derives J(Le P(Supply.price(it lg(rn f z)))) -> derives J(Le(K 2)(Supply.price(it out(rn f z)))) ->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocated.raw_table G (it sm z));intros I f m S bound small.
 eapply(StageAllocation.open_at I (rn f z) lg 3 levels);intros J g u P K group.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(u _ (m _ src))as raw';pose proof(u _ (m _ old))as old'.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,model_rename in raw'.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,TypingViews.model_ren in old'.
 pose proof(u _ small)as smaller;rewrite model_rename in smaller;cbn [rename_term] in smaller;rewrite !ArithmeticTermTowerBounds.iterate_rename,!rename_term_comp in smaller.
 apply(use J _ (rn g S) P K (Supply.join _ _ _ _ _ m u)).
 - eapply assemble;[exact raw'|exact old'|exact smaller|]. rewrite <- (rename_term_comp z g f);exact group.
 - rewrite <- (rename_term_comp z g f);exact(StageModels.raw_bound _ _ _ _ _ _ group).
 - rewrite <- (rename_term_comp z g f);exact(fst(StageModels.members _ _ _ _ _ _ group 2 ltac:(lia))).
Qed.

Theorem allocate G z Z (use:forall J f R H S P K, mv G J f ->
 AgreementProjectedRows.supply J(params(rn f z)R H S P K)->
 derives J(Le P(Supply.price(it lg(rn f z)))) -> derives J(Le(K 2)(Supply.price(it out(rn f z)))) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(StageAllocation.open_at G z 0 1 (fun _=>0));intros I f m R H group.
 pose(raw0:=StageModels.raw_model _ _ _ _ _ _ group).
 pose(old0:=snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 eapply(at_source I (rn f z)R(H 0) _ raw0 old0);intros J g S P K u fund pc kc.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use J _ (rn g R) (rn g(H 0)) S P K (Supply.join _ _ _ _ _ m u)).
 all: rewrite <- (rename_term_comp z g f); assumption.
Qed.
Print Assumptions allocate.
