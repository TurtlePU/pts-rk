(** Preserve the numerical parameters of the worker selected under the
    nineteen construction-table quantifiers. The witness tables do not occur
    in the seven prices read by the physical root. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionModels ArithmeticWorkerConstructionLimits
 ArithmeticTypedModelSyntax ArithmeticOffsetEnvironmentSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroModelChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedCompletion ArithmeticFusedOuterChoice.
Module ArithmeticFusedOuterRootPriceChoice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation funded:=ArithmeticFusedFutureCompactChoice.funded.
Local Abbreviation budget:=ArithmeticFusedFutureCompactChoice.budget.
Local Abbreviation bw:=ArithmeticFusedFutureLiftedBudget.width.
Local Abbreviation visible:=ArithmeticFusedFutureMapChoice.visible.
Local Abbreviation credit:=ArithmeticFusedFuturePhysicalAssembly.credit_limit.
Inductive field:=Syntax|Normal|Worker|Entries|Scopes|Destination|Completion.
Definition value W i:=match i with
 |Syntax=>syntax_bound (src W)|Normal=>normal_bound (src W)|Worker=>worker_bound (src W)|Entries=>entry_bound (src W)
 |Scopes=>ArithmeticWorkerConstructionSetup.scope_bound W|Destination=>ArithmeticWorkerConstructionSetup.destination_bound W
 |Completion=>ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport W) end.
Definition quote K i:=match i with
 |Syntax=>syntax_bound K|Normal=>normal_bound K|Worker=>worker_bound K|Entries=>entry_bound K
 |Scopes=>ArithmeticWorkerConstructionLimits.scope_limit K|Destination=>ArithmeticWorkerConstructionLimits.destination K
 |Completion=>ArithmeticWorkerConstructionLimits.transport_completion K end.
Definition compact w h:=ArithmeticTypedModelSyntax.instance (budget w h) Zero Zero Zero Zero.
Definition priced w h W:=forall i,value W i=quote (compact w h) i.
Lemma value_ren W i f:rn f (value W i)=value (ArithmeticWorkerConstructionSetup.rename_parameters f W) i.
Proof. destruct i;reflexivity. Qed.
Lemma quote_ren K i f:rn f (quote K i)=quote (rename_parameters f K) i.
Proof. destruct i;[reflexivity|reflexivity|reflexivity|reflexivity|apply ArithmeticWorkerConstructionLimits.scope_limit_rename|
 apply ArithmeticWorkerConstructionLimits.destination_rename|apply ArithmeticWorkerConstructionLimits.transport_completion_rename]. Qed.
Lemma compact_ren w h f:rename_parameters f (compact w h)=compact (rn f w) (rn f h).
Proof. unfold compact;rewrite ArithmeticTypedModelSyntax.instance_rename,ArithmeticFusedFutureCompactChoice.budget_ren;reflexivity. Qed.
Lemma priced_ren w h W f:priced w h W->priced (rn f w) (rn f h) (ArithmeticWorkerConstructionSetup.rename_parameters f W).
Proof. intros H i;rewrite <-value_ren,H,quote_ren,compact_ren;reflexivity. Qed.
Definition construction G K X (H:derives G (conditions K))
 (next:forall J f,mv G J f->forall W,(forall i,value W i=quote (rename_parameters f K) i)->
  src W=rename_parameters f K->derives J (ArithmeticWorkerConstructionSetup.conditions W)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticWorkerConstructionModels.construct G K H)].
 eapply (next _ (fun i=>19+i) (ArithmeticFusedZeroFrameWitnesses.raised 19 _ G _)
  (ArithmeticWorkerConstructionLimits.instance (up_parameters 19 K) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)));
 [intro i;destruct i;reflexivity|reflexivity|apply here].
Defined.
Definition from_maps G L w h X (map_ready:derives G (ArithmeticFusedFutureMapChoice.ready L w h))
 (next:forall J f,mv G J f->forall W,priced (rn f w) (rn f h) W->
 derives J (funded (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) W (rn f w) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (budget w h) X);intros J f a R N U I model _.
 rewrite ArithmeticFusedFutureCompactChoice.budget_ren in model.
 pose (K:=ArithmeticTypedModelSyntax.instance (budget (rn f w) (rn f h)) R N U I).
 pose (mk:=ArithmeticTypedModelSyntax.ready J _ _ _ _ _ model).
 pose proof (a _ map_ready) as lm;rewrite ArithmeticFusedFutureMapChoice.ready_ren in lm.
 pose (cap:=ArithmeticFusedFutureCompactChoice.read _ _ _ _ R N U I lm).
 apply (construction _ K _ mk);intros J' g b W signature eq hw;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next _ (fun i=>g (f i))).
 - exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ a b).
 - intro i;rewrite signature,<-quote_ren.
   assert (eqp:quote K i=quote (compact (rn f w) (rn f h)) i) by (destruct i;reflexivity).
   rewrite eqp,quote_ren,compact_ren,!ArithmeticEquality.rename_term_comp;reflexivity.
 - pose proof (b _ lm) as lm';rewrite ArithmeticFusedFutureMapChoice.ready_ren,!ArithmeticEquality.rename_term_comp in lm'.
   pose proof (b _ cap) as cap';rewrite ArithmeticFusedFutureCompactChoice.cap_ren,!ArithmeticEquality.rename_term_comp in cap'.
   unfold ArithmeticOffsetEnvironmentSetup.rename_parameters in *;rewrite ArithmeticOffsetEnvironmentSetup.map_parameters_compose in lm',cap'.
   assert (eqm:ArithmeticOffsetEnvironmentSetup.map_parameters (fun t=>rn g (rn f t)) L=
     ArithmeticOffsetEnvironmentSetup.map_parameters (rn (fun j=>g (f j))) L)
    by (apply ArithmeticOffsetEnvironmentSetup.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
   rewrite eqm in lm',cap'. apply and_intro;[exact lm'|apply and_intro;[exact hw|rewrite eq;exact cap']].
Defined.
Definition worker G w h X (next:forall J f,mv G J f->forall L W,priced (rn f w) (rn f h) W->
 derives J (funded L W (rn f w) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticFusedFutureMapChoice.construct G w h X);intros J f a L lm.
 apply (from_maps _ L (rn f w) (rn f h) _ lm);intros J' g b W price fund;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next _ (fun i=>g (f i)));[exact (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ a b)|
 rewrite !ArithmeticEquality.rename_term_comp in price;exact price|rewrite !ArithmeticEquality.rename_term_comp in fund;exact fund].
Defined.
Definition choice G O C D w h X (next:forall J f,mv G J f->forall L W a,priced (bw (rn f w) (rn f h)) (rn f h) W->
 derives J (funded L W (bw (rn f w) (rn f h)) (rn f h))->
 derives J (ArithmeticFusedFutureBinderChoice.chosen (rename_parameters f O) W (rn f C) (rn f D)
 (bw (rn f w) (rn f h)) (visible (bw (rn f w) (rn f h)) (rn f h))
 (credit (visible (bw (rn f w) (rn f h)) (rn f h))) (rn f h) a)->derives J (rename_formula f X)):derives G X.
Proof.
 apply (worker G (bw w h) h X);intros J f first L W priced0 fund.
 rewrite ArithmeticFusedFutureLiftedBudget.width_ren in priced0,fund.
 pose (w1:=bw (rn f w) (rn f h)). pose (m1:=visible w1 (rn f h)).
 eapply (ArithmeticFusedFutureBinderChoice.construct J (rename_parameters f O) W (rn f C) (rn f D) w1 m1 (credit m1) (rn f h)).
 intros J' g second a chosen;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (priced_ren _ _ _ g priced0) as shape;rewrite ArithmeticFusedFutureLiftedBudget.width_ren,!ArithmeticEquality.rename_term_comp in shape.
 pose proof (second _ fund) as ff;rewrite ArithmeticFusedFutureCompactChoice.funded_ren,ArithmeticFusedFutureLiftedBudget.width_ren,
   !ArithmeticEquality.rename_term_comp in ff.
 unfold m1,w1 in chosen;rewrite ArithmeticFusedFutureGuardedCompletion.credit_ren,ArithmeticFusedFutureMapChoice.visible_ren,
  ArithmeticFusedFutureLiftedBudget.width_ren,!ArithmeticEquality.rename_term_comp in chosen.
 eapply (next J' (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ first second) _ _ a);[exact shape|exact ff|].
 assert (eq:rename_parameters g (rename_parameters f O)=rename_parameters (fun i=>g (f i)) O)
 by (unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 rewrite eq in chosen;exact chosen.
Defined.
End ArithmeticFusedOuterRootPriceChoice.
Print Assumptions ArithmeticFusedOuterRootPriceChoice.choice.
