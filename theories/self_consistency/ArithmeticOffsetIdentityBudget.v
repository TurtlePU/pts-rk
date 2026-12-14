(** Pay the identity basis from the actual compact/prefix selection. The
    additional reserve depends only on the retained ORIGINAL observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceChoice
 ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticUniformRawReplacement
 ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScopeOperations ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticFusedZeroSelection ArithmeticFusedZeroReplayReserve ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureSourceReserve
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureTyping
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureOffsetEntries ArithmeticOffsetIdentityEntry ArithmeticOffsetIdentityEnvironment
 ArithmeticFusedSpineDuplicate ArithmeticFormulaActions ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureBinderActions ArithmeticTypedOffsetPrefix.
Module ArithmeticOffsetIdentityBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Q:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation seed:=ArithmeticFusedFutureSourceReserve.bound.
Local Abbreviation ic:=ArithmeticIdentityReplaceChoice.instance.
Definition reserve O:=ArithmeticIdentityReplaceChoice.price (seed O).
Lemma reserve_ren O f:rename_term f (reserve O)=reserve (rename_parameters f O).
Proof. unfold reserve;rewrite ArithmeticIdentityReplaceChoice.price_ren,ArithmeticFusedFutureSourceReserve.bound_ren;reflexivity. Qed.
Definition seed_price G O:derives G (Le (seed O) (reserve O)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticIdentityReplaceChoice.syntax_price]. Defined.
Definition syntax_price G O:derives G (Le (syntax_bound O) (reserve O)).
Proof. eapply transitive;[apply ArithmeticFusedFutureSourceReserve.syntax|apply seed_price]. Defined.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in getH T].
Definition base_completion G L (M:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)):
 derives G (Le (ArithmeticOffsetEnvironmentSetup.base_bound L) (ArithmeticOffsetEnvironmentSetup.completion_bound L)).
Proof.
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|].
 eapply transitive;[exact (ArithmeticOffsetEnvironmentSetup.offset_cover _ _ M)|].
 eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope
 [Add (ArithmeticOffsetEnvironmentSetup.offset_bound L) (ArithmeticOffsetEnvironmentSetup.offset_bound L);ArithmeticOffsetEnvironmentSetup.offset_bound L] 1)|].
 exact (ArithmeticOffsetEnvironmentSetup.scope_cover _ _ M).
Defined.
Section Selected.
Variables (G:list formula) (O U:parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (L:ArithmeticOffsetEnvironmentSetup.parameters) (P:ArithmeticTypingOffsetParameters.parameters) (J:parameters)
 (w credit h n C t T R N S V A:term).
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let I:=ic (seed O) R N S V A.
Variables (MO:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w m credit h))
 (PA:derives G (Le (reserve O) w)) (TY:derives G (typing O n C t T))
 (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)).
Let MAP:=and_left _ _ _ F.
Let MW:=and_left _ _ _ (and_right _ _ _ F).
Let PRICES:=and_right _ _ _ (and_right _ _ _ F).
Let MP:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ CH)).
Let MJ:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ CH))).
Let COSTS:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ CH)).
Let MK:=ArithmeticWorkerConstructionSetup.source_conditions _ _ MW.
Let ML:=and_left _ _ _ MAP.
Let MQ:=ArithmeticTypingOffsetModels.substitution_conditions _ _ MP.
Definition replay:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.room;repeat first [exact MJ|exact MK|getH COSTS|getH PRICES|apply and_intro]. Defined.
Definition fixed:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L J m).
Proof. unfold ArithmeticFusedFutureEnvironmentStep.fixed;repeat first [exact MW|exact ML|exact replay|getH MAP|getH PRICES|getH COSTS|apply and_intro]. Defined.
Definition base_input:derives G (Le (ArithmeticOffsetEnvironmentSetup.base_bound L) (ArithmeticOffsetSubstitutionSetup.source_bound (Q P))).
Proof.
 eapply transitive;[exact (base_completion _ _ ML)|].
 eapply transitive with (t:=syntax_bound (K W));[getH PRICES|].
 eapply transitive;[exact (ArithmeticWorkerConstructionSetup.source_scope_include _ _ MW)|getH COSTS].
Defined.
Definition identity_source:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.source_bound L)).
Proof. eapply transitive;[apply ArithmeticIdentityReplaceChoice.syntax_price|].
 eapply transitive;[exact PA|eapply transitive;[apply ArithmeticUniformRawReplacement.data_cover|getH MAP]]. Defined.
Definition identity_base:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticOffsetEnvironmentSetup.base_bound L)).
Proof. eapply transitive;[exact identity_source|].
 eapply transitive with (t:=ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (ArithmeticOffsetEnvironmentSetup.source_bound L));[|getH MAP].
 apply ArithmeticScopeCarrier.carrier_bound,ArithmeticAdditionCancellation.extend_right. Defined.
Definition length_seed:derives G (Le n (seed O)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;C;t;T] 0 TY)|apply ArithmeticFusedFutureSourceReserve.normal]. Defined.
Definition length_width:derives G (Le n w).
Proof. eapply transitive;[exact length_seed|eapply transitive;[apply seed_price|exact PA]]. Defined.
Definition width_visible:derives G (Le w m).
Proof. unfold m,ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick. Defined.
Definition ready:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h n Zero Zero Zero Zero)).
Proof.
 unfold ArithmeticFusedFutureOffsetEntries.ready;apply and_intro;[exact fixed|apply and_intro;[exact MQ|]].
 apply and_intro;[getH COSTS|apply and_intro;[getH PRICES|apply and_intro]].
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact length_width|].
   unfold m,ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick.
 - apply and_intro;[getH MAP|apply and_intro;[getH COSTS|apply and_intro;[getH MAP|]]].
   apply and_intro;[eapply transitive;[exact length_width|exact width_visible]|apply and_intro;apply zero].
Defined.
Definition basis:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h n C t T).
Proof.
 assert (IW:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) w)) by (eapply transitive;[apply ArithmeticIdentityReplaceChoice.syntax_price|exact PA]).
 assert (IB:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) w)) by (eapply transitive;[apply ArithmeticIdentityReplaceChoice.worker_price|exact PA]).
 assert (SW:derives G (Le (syntax_bound O) w)) by (eapply transitive;[apply syntax_price|exact PA]).
 unfold ArithmeticOffsetIdentityEnvironment.basis,ArithmeticOffsetIdentityEnvironment.fields;cbn [fold_right].
 apply and_intro;[exact MO|apply and_intro].
 - unfold ArithmeticFusedSpineDuplicate.identity_origin;apply and_intro;[exact MI|apply and_intro;[exact MK|apply and_intro]];
   eapply transitive with (t:=w);[exact IW|getH PRICES|exact IB|getH PRICES].
 - apply and_intro;[exact MP|apply and_intro;[exact ready|apply and_intro]].
   + exact (ArithmeticFusedZeroReplayReserve.from_rank_one _ J (K W) m replay).
   + apply and_intro.
     * eapply transitive;[apply ArithmeticFusedFutureSourceReserve.scope|apply ArithmeticAdditionCancellation.extend_right].
     * apply and_intro;[apply ArithmeticFusedFutureSourceReserve.classifier|apply and_intro].
       -- eapply transitive;[exact identity_base|exact base_input].
       -- apply and_intro.
          ++ eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ MQ)|getH COSTS].
          ++ apply and_intro;[exact identity_base|apply and_intro;[exact identity_source|apply and_intro;[exact length_seed|apply and_intro;[exact TY|]]]].
             apply and_intro;[eapply transitive;[exact SW|exact width_visible]|apply and_intro;[exact base_input|apply and_intro]].
             ** eapply transitive;[exact SW|eapply transitive;[getH COSTS|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ MP)]].
             ** apply eq_reflexivity.
Defined.
End Selected.
Definition construct G O U W L P J w credit h n C t T X
 (MO:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (PA:derives G (Le (reserve O) w)) (TY:derives G (typing O n C t T))
 (next:forall H f,ArithmeticFusedZeroFrameWitnesses.move G H f->forall I,
 derives H (ArithmeticOffsetIdentityEnvironment.basis (rename_parameters f O) I (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J)
 (ArithmeticFusedFutureMapChoice.visible (rename_term f w) (rename_term f h)) (rename_term f h) (rename_term f n)
 (rename_term f C) (rename_term f t) (rename_term f T))->derives H (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticIdentityReplaceChoice.construct G (seed O) X);intros H f mv R N S V A MI.
 rewrite ArithmeticFusedFutureSourceReserve.bound_ren in MI.
 pose proof (mv _ MO) as OM;rewrite conditions_rename in OM.
 pose proof (mv _ F) as FF;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in FF.
 pose proof (mv _ CH) as HH;rewrite ArithmeticFusedFutureBinderActions.obs_ren,ArithmeticFusedFutureMapChoice.visible_ren in HH.
 pose proof (mv _ PA) as PP;cbn [rename_formula] in PP;rewrite reserve_ren in PP.
 pose proof (mv _ TY) as TT;rewrite typing_rename in TT.
 eapply (next _ f mv (ic (seed (rename_parameters f O)) R N S V A)).
 exact (basis H (rename_parameters f O) (rename_parameters f U) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J)
 (rename_term f w) (rename_term f credit) (rename_term f h) (rename_term f n) (rename_term f C) (rename_term f t) (rename_term f T)
 R N S V A OM FF HH PP TT MI).
Defined.
Definition environment G O U W L P J S w credit h n C t T d D
 (MO:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (PA:derives G (Le (reserve O) w)) (TY:derives G (typing O n C t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D)):
 derives G (ArithmeticOffsetIdentityEnvironment.result O S P W (ArithmeticFusedFutureMapChoice.visible w h) n C d D).
Proof.
 eapply (construct _ O U W L P J w credit h n C t T);[exact MO|exact F|exact CH|exact PA|exact TY|].
 intros H f mv I BI;rewrite ArithmeticOffsetIdentityEnvironment.result_ren,ArithmeticFusedFutureMapChoice.visible_ren.
 pose proof (mv _ PF) as PP;rewrite ArithmeticTypedOffsetPrefix.state_rename in PP.
 eapply (ArithmeticOffsetIdentityEnvironment.construct _ (rename_parameters f O) I
 (ArithmeticWorkerConstructionSetup.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f S)
 (ArithmeticFusedFutureMapChoice.visible (rename_term f w) (rename_term f h)) (rename_term f h)
 (rename_term f n) (rename_term f C) (rename_term f t) (rename_term f T) (rename_term f d) (rename_term f D));
 [exact BI|exact (mv _ BD)|exact PP].
Defined.
End ArithmeticOffsetIdentityBudget.
Print Assumptions ArithmeticOffsetIdentityBudget.basis.
Print Assumptions ArithmeticOffsetIdentityBudget.construct.
Print Assumptions ArithmeticOffsetIdentityBudget.environment.
