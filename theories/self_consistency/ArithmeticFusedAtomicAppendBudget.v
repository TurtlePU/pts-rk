(** The existing reset allowance also pays for the larger atomic append.
    Entry replay keeps its original budget; appending uses the reset width. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCallBounds
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax
 ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticFusedFutureEnvironmentStep ArithmeticFusedSpineExtension
 ArithmeticFusedZeroSelection ArithmeticFusedZeroReentry ArithmeticFusedZeroReplayReserve ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedRankOneResetReplay ArithmeticUniformRawReplacement ArithmeticRawReplacementTotalModelSyntax ArithmeticRawReplacementTotalSetup
 ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentSetup ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier
 ArithmeticScopeModelRecovery ArithmeticScopePolynomialRecovery ArithmeticEnvironmentScopeRecovery ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax ArithmeticFormulaActions ArithmeticBinaryConstructors
 ArithmeticStandardBetaBounds ArithmeticVariableListBounds ArithmeticNumericEnvelopes ArithmeticFusedZeroBinderBudget
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticCheckerFacts
 ArithmeticFusedFutureRankOneResult ArithmeticWorkerBodyRankOneOrigin ArithmeticFusedEnvironmentWidth
 ArithmeticEnvironmentLiftBudget ArithmeticWorkerBodyRankOneResult ArithmeticContextInsertionSyntax.
Module ArithmeticFusedAtomicAppendBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation price:=ArithmeticFusedRankOneReplaySyntax.cost.
Local Abbreviation raw:=ArithmeticUniformRawReplacement.size.
Local Abbreviation data:=ArithmeticUniformRawReplacement.data_limit.
Local Abbreviation syn:=ArithmeticUniformRawReplacement.syntax_limit.
Local Abbreviation env B:=(ArithmeticIteratedEnvironmentBounds.target_limit (syn B) (data B)).
Local Abbreviation get:=ArithmeticEnvironmentLookupShiftConstruction.limit.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in getH T].
Definition budget m:=ArithmeticFusedRankOneResetReplay.width (ArithmeticFusedRankOneReplaySyntax.sibling m).
Lemma budget_ren m f:rename_term f (budget m)=budget (rename_term f m).
Proof. unfold budget;rewrite ArithmeticFusedRankOneResetReplay.width_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren;reflexivity. Qed.
Lemma sibling_sub m f:subst_term f (ArithmeticFusedRankOneReplaySyntax.sibling m)=ArithmeticFusedRankOneReplaySyntax.sibling (subst_term f m).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.sibling,ArithmeticFusedRankOneReplaySyntax.computed;
 cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;
 unfold ArithmeticFusedRankOneReplaySyntax.visible,ArithmeticFusedZeroBinderBudget.data;
 cbn [subst_term];rewrite !ArithmeticEnvironmentLiftBudget.budget_subst;reflexivity. Qed.
Local Lemma largest_sub m f:subst_term f (ArithmeticFusedRankOneResetReplay.largest m)=ArithmeticFusedRankOneResetReplay.largest (subst_term f m).
Proof. unfold ArithmeticFusedRankOneResetReplay.largest;rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticVariableListBounds.limit_subst;reflexivity. Qed.
Local Lemma width_sub m f:subst_term f (ArithmeticFusedRankOneResetReplay.width m)=ArithmeticFusedRankOneResetReplay.width (subst_term f m).
Proof. unfold ArithmeticFusedRankOneResetReplay.width;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite largest_sub;reflexivity. Qed.
Lemma budget_sub m f:subst_term f (budget m)=budget (subst_term f m).
Proof. unfold budget;rewrite width_sub,sibling_sub;reflexivity. Qed.
Definition visible G m:derives G (Le m (ArithmeticFusedRankOneReplaySyntax.visible m)).
Proof. unfold ArithmeticFusedRankOneReplaySyntax.visible,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition sibling G m:derives G (Le m (ArithmeticFusedRankOneReplaySyntax.sibling m)).
Proof. eapply transitive;[apply visible|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition original G m:derives G (Le m (budget m)).
Proof. apply ArithmeticFusedZeroReplayReserve.original_bound. Defined.
Definition input_price G m:derives G (Le m (ArithmeticFusedRankOneReplaySyntax.cost m)).
Proof. eapply transitive;[apply visible|].
 eapply transitive;[exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Natural
 [ArithmeticFusedRankOneReplaySyntax.visible m;ArithmeticFusedRankOneReplaySyntax.visible m] 0)|].
 unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick. Defined.
Definition variable_carrier G w:derives G (Le w (ArithmeticVariableListBounds.limit w)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Natural [w;w] 0)|].
 eapply transitive;[apply ArithmeticNumericEnvelopes.head_bound,ArithmeticNumericEnvelopes.value_envelope|
 apply ArithmeticVariableListBounds.numeric_capacity,reflexive]. Defined.
Definition append G m E u (BE:derives G (Le E m))
 (BU:derives G (Le u (ArithmeticFusedRankOneReplaySyntax.sibling m))):
 derives G (Le (ArithmeticCheckerProgram.binary GExtend E u) (budget m)).
Proof.
 eapply transitive with (t:=ArithmeticFusedRankOneResetReplay.largest (ArithmeticFusedRankOneReplaySyntax.sibling m)).
 - eapply ArithmeticStandardBetaBounds.binary_monotone;[|exact BU].
   eapply transitive;[exact BE|eapply transitive;[apply sibling|apply variable_carrier]].
 - unfold budget,ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick.
Defined.
Definition result G N m k n E t u (MN:derives G (conditions N))
 (ST:derives G (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) ArithmeticCheckerProgram.Scope [k;t]))
 (ES:derives G (ArithmeticTypedEnvironmentSyntax.scoped N n k E)) (NF:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (BN:derives G (Le n m)) (BE:derives G (Le E m)) (BT:derives G (Le t m))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced N (Succ Zero) n E t u)):
 derives G (And (Le u (ArithmeticFusedRankOneReplaySyntax.sibling m))
 (And (ArithmeticCheckerFacts.fact (syntax_table N) (Succ (syntax_bound N)) ArithmeticCheckerProgram.Scope [n;u])
 (ArithmeticHereditaryNormalSyntax.normal N n u))).
Proof.
 pose proof (ArithmeticHereditaryNormal.replace_normal _ N (Succ Zero) n E t u MN R NF) as NU.
 apply and_intro.
 - eapply (ArithmeticFusedFutureRankOneResult.output _ N (ArithmeticFusedRankOneReplaySyntax.visible m) k n E t u);
   [exact MN|exact ST|exact ES|exact NF|eapply transitive;[exact BN|apply visible]|
   eapply transitive;[exact BE|apply visible]|eapply transitive;[exact BT|apply visible]|exact R].
 - apply and_intro;[|exact NU].
   exact (ArithmeticWorkerBodyRankOneOrigin.scoped _ N n u MN
   (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [Succ Zero;n;E;t;u] 1 R)
   (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [Succ Zero;n;E;t;u] 4 R) NU).
Defined.
Definition data_syntax G B:derives G (Le (data B) (syn B)).
Proof. apply ArithmeticScopeCarrier.carrier_bound,ArithmeticAdditionCancellation.extend_right. Defined.
Definition data_size G B:derives G (Le (data B) (raw B)).
Proof. eapply transitive;[apply data_syntax|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition input_size G B:derives G (Le B (raw B)).
Proof. eapply transitive;[apply ArithmeticUniformRawReplacement.data_cover|apply data_size]. Defined.
Definition input_environment G B:derives G (Le B (env B)).
Proof. eapply transitive;[apply ArithmeticUniformRawReplacement.data_cover|eapply transitive;[apply data_syntax|]].
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|].
 eapply transitive;[apply ArithmeticIteratedEnvironmentBounds.offset_cover|apply ArithmeticIteratedEnvironmentBounds.completion_cover]. Defined.
Definition get_size G B:derives G (Le (get B) (raw B)).
Proof. eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [apply input_environment|apply input_environment|apply input_environment|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition raw_price G m:derives G (Le (raw (budget m)) (price m)).
Proof. eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component].
 unfold ArithmeticFusedRankOneResetReplay.cost,ArithmeticFusedRankOneResetReplay.value,budget;ArithmeticFusedZeroSelection.pick. Defined.
Definition zero G S N m (H:derives G (ArithmeticFusedRankOneReplaySyntax.room S N m)):
 derives G (ArithmeticFusedZeroReentry.reserve N (budget m)).
Proof.
 apply and_intro;[eapply transitive;[apply raw_price|getH H]|apply and_intro].
 - eapply transitive with (t:=price m);[|getH H].
   eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component].
   unfold ArithmeticFusedRankOneResetReplay.cost,ArithmeticFusedRankOneResetReplay.value,budget;ArithmeticFusedZeroSelection.pick.
 - eapply transitive with (t:=price m);[|getH H].
   eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component].
   unfold ArithmeticFusedRankOneResetReplay.cost,budget;ArithmeticFusedZeroSelection.pick.
Defined.
Definition lookups G S N m (H:derives G (ArithmeticFusedRankOneReplaySyntax.room S N m)):
 derives G (Le (get (budget m)) (worker_bound N)).
Proof. eapply transitive;[apply get_size|eapply transitive;[apply raw_price|getH H]]. Defined.
Definition scope G S N m (H:derives G (ArithmeticFusedRankOneReplaySyntax.room S N m)):
 derives G (Le (ArithmeticScopeCarrier.scope_limit (budget m)) (syntax_bound N)).
Proof. eapply transitive with (t:=price m);[|getH H].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component].
 unfold ArithmeticFusedRankOneResetReplay.cost,budget;ArithmeticFusedZeroSelection.pick. Defined.
Definition support G W L J m (H:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L J m)):
 derives G (ArithmeticFusedSpineExtension.support W J (budget m)).
Proof.
 assert (MW:derives G (ArithmeticWorkerConstructionSetup.conditions W)) by (getH H).
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (getH H).
 assert (BW:derives G (Le (raw (budget m)) (worker_bound (K W)))) by (eapply transitive;[apply raw_price|getH RR]).
 unfold ArithmeticFusedSpineExtension.support;apply and_intro;[exact MW|apply and_intro;[getH RR|apply and_intro]].
 - exact (zero _ J (K W) m RR).
 - apply and_intro;[eapply transitive;[apply data_size|exact BW]|apply and_intro].
   + eapply transitive;[apply input_size|eapply transitive;[exact BW|exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ MW)]].
   + repeat first [getH H|apply and_intro].
Defined.
End ArithmeticFusedAtomicAppendBudget.
Print Assumptions ArithmeticFusedAtomicAppendBudget.support.
Print Assumptions ArithmeticFusedAtomicAppendBudget.lookups.
Print Assumptions ArithmeticFusedAtomicAppendBudget.append.
Print Assumptions ArithmeticFusedAtomicAppendBudget.result.
