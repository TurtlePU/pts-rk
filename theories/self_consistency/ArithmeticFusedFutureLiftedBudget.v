(** The original finite envelope for repeated environment lifts pays for a
    fixed compact worker throughout a rank-one physical binder traversal.
    Its price is chosen before the prefix and the successive worker tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedDestinationCarriers ArithmeticHereditaryProgram ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderBudget ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureLiftedReplay ArithmeticSupportedLiftInstances ArithmeticSupportedLiftResult ArithmeticJointWorkerHelpers
 ArithmeticJointWorkerDataGuards ArithmeticBoundedWorkerLimits ArithmeticLiftedEnvironmentSyntax ArithmeticEnvironmentLiftBudget ArithmeticNumericEnvelopes.
Module ArithmeticFusedFutureLiftedBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module B:=ArithmeticFusedZeroBinderBudget.ArithmeticFusedZeroBinderBudget.
Module L:=ArithmeticFusedFutureLiftedReplay.ArithmeticFusedFutureLiftedReplay.
Module M:=ArithmeticFusedFutureMapChoice.ArithmeticFusedFutureMapChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module R:=ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation scoped:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation sh:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation nn N l c a:=(ArithmeticSupportedLiftInstances.output N l c a).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition width w h:=B.data w h.
Definition m w h:=M.visible (width w h) h.
Definition carries K N:=And (Le (syntax_bound K) (syntax_bound N)) (Le (worker_bound K) (worker_bound N)).
Definition state K N w d n k E:=And (carries K N) (And (B.profile w d n k E) (And (scoped K n k E) (normal K n E))).
Lemma width_ren w h f:rename_term f (width w h)=width (rename_term f w) (rename_term f h).
Proof. unfold width,B.data;cbn [rename_term];rewrite ArithmeticEnvironmentLiftBudget.budget_rename;reflexivity. Qed.
Definition initial G K w n k E (bn:derives G (Le n w)) (bk:derives G (Le k w)) (be:derives G (Le E w)) (s:derives G (scoped K n k E)) (q:derives G (normal K n E)):derives G (state K K w Zero n k E).
Proof. unfold state,carries;apply and_intro;[apply and_intro;apply reflexive|apply and_intro;[exact (B.initial _ _ _ _ _ bn bk be)|apply and_intro;assumption]]. Defined.
Definition carries_next G K N t c a (C:derives G (carries K N)):derives G (carries K (nn N t c a)).
Proof. apply and_intro;[eapply transitive;[field C|apply ArithmeticJointWorkerHelpers.source_syntax]|eapply transitive;[field C|]].
 eapply transitive;[|apply ArithmeticJointWorkerDataGuards.worker_data];eapply transitive;[|apply ArithmeticBoundedWorkerLimits.data_cover_0].
 apply ArithmeticCallBounds.forget_successor,ArithmeticCallBounds.forget_successor,reflexive. Defined.
Definition room G K N w h (N0:derives G (conditions N)) (K0:derives G (conditions K)) (C:derives G (carries K N))
 (B0:derives G (And (Le (R.cost (m w h)) (syntax_bound K)) (And (Le (R.cost (m w h)) (worker_bound K)) (Le (R.cost (m w h)) (normal_bound K))))):
 derives G (R.room N K (m w h)).
Proof. unfold R.room;repeat first [exact N0|exact K0|field C|field B0|apply and_intro]. Defined.
Definition inputs G O L0 W N w h d n k E C (M0:derives G (Y.funded L0 W (width w h) h)) (valid:derives G (state (src W) N w d n k E))
 (D:derives G (Le d h)) (MO:derives G (conditions O)) (MN:derives G (conditions N)) (sb:derives G (Le (syntax_bound O) w))
 (ctx:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]))
 (s:derives G (scoped N n k E)) (nf:derives G (normal N n E)):derives G (L.input O N (src W) (m w h) k C n E).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ M0)) as prices;pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ (and_left _ _ _ (and_right _ _ _ M0))) as ks.
 assert (pr:derives G (B.profile w d n k E)) by (field valid). pose proof (B.fields _ w h d n k E (syntax_bound O) pr D sb) as fields.
 assert (cover:derives G (Le (width w h) (m w h))) by (unfold m,M.visible;ArithmeticFusedZeroSelection.pick).
 assert (wr:derives G (R.room N (src W) (m w h))) by (eapply room;[exact MN|exact ks|field valid|repeat first [field prices|apply and_intro]]).
 assert (om:derives G (Le (syntax_bound O) (m w h))) by (eapply transitive;[field fields|exact cover]).
 assert (big:derives G (Le (syntax_bound O) (R.visible (m w h)))) by (eapply transitive;[exact om|eapply transitive;apply ArithmeticAdditionCancellation.extend_right]).
 assert (cost:derives G (Le (ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit (R.visible (m w h)))) (R.cost (m w h)))) by (unfold R.cost;ArithmeticFusedZeroSelection.pick).
 assert (floor:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound N))).
 { eapply transitive;[exact (ArithmeticScopeCarrier.field_limit G _ _ _ big big)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact cost|]]].
   eapply transitive;[field prices|field (and_left _ _ _ valid)]. }
 unfold L.input;repeat first [exact wr|exact floor|exact MO|exact ctx|exact om|exact s|exact nf|solve [eapply transitive;[|exact cover];field fields]|apply and_intro].
Defined.
Definition advance G O L0 W N w h d n k E C Y0 t c a (M0:derives G (Y.funded L0 W (width w h) h)) (valid:derives G (state (src W) N w d n k E))
 (D:derives G (Le d h)) (MO:derives G (conditions O)) (MN:derives G (conditions N)) (sb:derives G (Le (syntax_bound O) w))
 (ctx:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]))
 (s:derives G (scoped N n k E)) (nf:derives G (normal N n E)) (mm:derives G (conditions (nn N t c a))) (SH:derives G (sh (nn N t c a) E Y0)):
 derives G (state (src W) (nn N t c a) w (Succ d) (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y0)).
Proof.
 pose (NN:=nn N t c a).
 assert (inc:derives G (carries N NN)) by (apply carries_next;apply and_intro;apply reflexive).
 assert (valid0:derives G (state (src W) NN w d n k E)) by (apply and_intro;[apply carries_next;field valid|field valid]).
 assert (es:derives G (scoped NN n k E)) by (eapply (ArithmeticTypedDestinationCarriers.worker _ N NN ArithmeticHereditaryProgram.EnvScope);[exact MN|exact mm|field inc|field inc|exact s]).
 assert (en:derives G (normal NN n E)) by (eapply (ArithmeticTypedDestinationCarriers.normal_environment _ N NN);[exact MN|exact mm|field inc|apply ArithmeticJointWorkerHelpers.source_normal|apply ArithmeticJointWorkerHelpers.source_entry|exact nf]).
 pose proof (inputs _ _ _ _ _ _ _ _ _ _ _ _ M0 valid0 D MO mm sb ctx es en) as I.
 pose proof (L.advance _ O NN (src W) (m w h) k C n E Y0 I ltac:(field valid) ltac:(field valid) SH) as low.
 unfold state;apply and_intro;[apply carries_next;field valid|apply and_intro;[eapply (B.next _ NN);[exact mm|exact SH|field valid]|apply and_intro;[field (and_left _ _ _ low)|field low]]].
Defined.
End ArithmeticFusedFutureLiftedBudget.
Print Assumptions ArithmeticFusedFutureLiftedBudget.inputs.
Print Assumptions ArithmeticFusedFutureLiftedBudget.advance.
