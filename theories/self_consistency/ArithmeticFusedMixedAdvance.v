(** The sequential beta calculation keeps every sibling's checked typing in Q.
    The computed subject and its complete classifier stay available in the
    same early worker K at every step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedDestinationCarriers ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticDiscreteOrder ArithmeticScopeCarrier ArithmeticStructuralCallBounds ArithmeticContextConstructors ArithmeticAuxiliaryScope ArithmeticWorkerBodyRankOneOrigin
 ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedSpineTelescope ArithmeticFusedSpineOrigin ArithmeticFusedSpineReplay ArithmeticFusedSpineTyping ArithmeticFusedSpineStep
 ArithmeticFusedSpineTrace ArithmeticFusedSpineComparison ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroObserved ArithmeticFusedZeroHead
 ArithmeticJointEnvironment ArithmeticFusedWorkerRow ArithmeticFusedZeroVisibleBudget ArithmeticUniformRawReplacement ArithmeticSupportedLiftResult ArithmeticFusedSpineHead ArithmeticFusedSpineDuplicate
 ArithmeticJointApplicationAssembly ArithmeticJointStructuralCases ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSpineAdvance ArithmeticFusedMixedTelescope ArithmeticFusedZeroReentry ArithmeticFusedMixedExport ArithmeticFusedSpineOperations ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecoverySyntax.
Module ArithmeticFusedMixedAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation scope:=ArithmeticFusedSpineTelescope.scope.
Local Abbreviation context:=ArithmeticFusedSpineTelescope.context.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation mapenv:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation work N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].

Local Abbreviation step:=ArithmeticFusedSpineAdvance.step.
Local Abbreviation earlier:=ArithmeticFusedSpineAdvance.earlier.
Local Abbreviation found:=ArithmeticFusedSpineAdvance.found.
Local Abbreviation resource:=ArithmeticFusedSpineAdvance.resource.
Definition allowance K Q N m:=And (conditions Q) (And (ArithmeticFusedZeroReentry.reserve K m)
 (And (Le (ArithmeticPolynomialWorkerScope.capacity m) (syntax_bound K))
 (And (Le (ArithmeticRawNormalRecoverySyntax.limit (invoke Scope [m;m])) (normal_bound K))
 (Le (ArithmeticPolynomialWorkerScope.capacity m) (syntax_bound N))))).
Definition operation O P N Q m (f:nat->term):=let K:=src P in And (mapenv K (f 4) (f 5)) (And (context O (f 0) (f 1))
 (And (ArithmeticJointEnvironment.environment O K Q m Zero (f 0) (f 1) (f 2) (f 3) (f 4))
 (And (typed Q (f 2) (f 3) (f 6) (f 11)) (And (Not (lambda (f 6)))
 (And (work N SubstituteForm [Zero;Zero;f 2;f 10;f 6;f 13]) (work N SubstituteForm [Zero;Zero;f 2;f 12;f 6;f 14])))))).
Definition next O K Q m (f:nat->term) a b c:=And (ArithmeticFusedMixedTelescope.extended O K Q m (f 0) (f 1) (f 2) (f 3) (f 4) a (f 6))
 (ArithmeticFusedSpineOperations.outputs K (step m f a b c)).
Definition advance G I P O Q N T w m f a b c (R:derives G (resource I P O N N T w m f)) (OLD:derives G (earlier O P T w f))
 (OP:derives G (operation O P N Q m f)) (F:derives G (found O P f a b c)) (Z:derives G (allowance (src P) Q N m))
 (SL:derives G (Le (Lam (f 9) (f 10)) (ArithmeticUniformRawReplacement.size w))) (PL:derives G (Le (Pi (f 11) (f 12)) (ArithmeticUniformRawReplacement.size w))):
 derives G (next O (src P) Q m f a b c).
Proof.
 pose (K:=src P). assert (CP:derives G (ArithmeticFusedSpineComparison.resources I P N K m (f 2) (f 6))) by (get R).
 assert (RP:derives G (ArithmeticFusedSpineTrace.resources I P N O m)) by (get R). assert (MR:derives G (ArithmeticFusedSpineDuplicate.comparison P N)) by (get CP).
 assert (HP:derives G (ArithmeticFusedSpineHead.room N K m)) by (get CP). assert (ID:derives G (ArithmeticFusedSpineDuplicate.identity_origin I K)) by (get CP).
 assert (MO:derives G (conditions O)) by (get RP). assert (MK:derives G (conditions K)) by (get HP). assert (MN:derives G (conditions N)) by (get HP).
 assert (B:derives G (ArithmeticFusedZeroVisibleBudget.fields w (f 2) (f 0) (f 4) (f 7) (f 8))) by (get OLD).
 assert (EB:derives G (ArithmeticFusedSpineExtension.state K (f 2) (f 0) (f 4))) by (get OLD).
 assert (TQ:derives G (typed Q (f 2) (f 3) (f 6) (f 11))) by (get OP).
 assert (bn:derives G (Le (f 2) m)) by (eapply transitive with (t:=w);[get B|get R]).
 assert (ba:derives G (Le a m)).
 { eapply transitive with (t:=f 7);[|eapply transitive with (t:=w);[get B|get R]]. eapply right_equality;[apply symmetry;get F|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]. }
 assert (bb:derives G (Le b m)) by (eapply transitive with (t:=f 7);[apply ArithmeticCallBounds.forget_successor;get F|eapply transitive with (t:=w);[get B|get R]]).
 assert (bc:derives G (Le c m)) by (eapply transitive with (t:=f 8);[apply ArithmeticCallBounds.forget_successor;get F|eapply transitive with (t:=w);[get B|get R]]).
 assert (uu:derives G (Le (f 6) m)) by (eapply transitive with (t:=Ext (f 4) (f 6));[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|get R]).
 assert (vv:derives G (Le (f 10) m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[exact SL|get R]]).
 assert (xx:derives G (Le (f 11) m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|eapply transitive;[exact PL|get R]]).
 assert (cc:derives G (Le (f 12) m)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[exact PL|get R]]).
 assert (bk:derives G (Le m (worker_bound K))) by (eapply transitive with (t:=ArithmeticFusedSpineTelescope.get_limit m);[exact (ArithmeticCallBounds.call_field G (slot EnvGet) [m;m;m] 0)|get R]).
 pose proof (ArithmeticFusedMixedTelescope.sibling G K Q m (f 2) (f 3) (f 6) (f 11) MK ltac:(get Z) ltac:(get Z) ltac:(get Z) bn uu TQ) as X.
 pose proof (and_right _ _ _ X) as TU. pose proof (and_left _ _ _ X) as su.
 assert (nu:derives G (normal N (f 2) (f 6))).
 { assert (sup:derives G (ArithmeticFusedSpineExtension.support P N m)) by (get R).
   eapply (ArithmeticJointApplicationAssembly.normal_fact G K N ArithmeticNormalizedProgram.Normal [f 2;f 6]);[exact MK|exact MN|get HP|get sup|get TU]. }
 assert (asrc:derives G (Le a (Add (f 7) (f 8)))).
 { eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply right_equality;[apply symmetry;get F|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]. }
 assert (bsrc:derives G (Le b (Add (f 7) (f 8)))) by
   (eapply transitive;[apply ArithmeticCallBounds.forget_successor;get F|apply ArithmeticAdditionCancellation.extend_right]).
 assert (csrc:derives G (Le c (Add (f 7) (f 8)))) by
   (eapply transitive;[apply ArithmeticCallBounds.forget_successor;get F|apply ArithmeticDigitBounds.extend_left]).
 assert (scope_cap:forall t,derives G (Le t (Add (f 7) (f 8)))->derives G (Le (invoke Scope [Succ (f 0);t]) (syntax_bound O))).
 { intros t bt;eapply transitive with (t:=invoke Scope [Succ (f 0);Add (f 7) (f 8)]);[|get R]. unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 assert (nlam:derives G (normal O (f 0) (Lam a b))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ OLD))];split;[apply eq_reflexivity|split;[get F|exact tt]]. }
 pose proof (ArithmeticFusedZeroHead.children G O ArithmeticBinaryConstructors.LamNode (f 0) a b MO nlam) as kids.
 assert (sa:derives G (scope O (f 0) a)).
 { eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound O) (syntax_bound O) (syntax_bound O));
   [apply reflexive|exact (original_model _ _ MO)|exact (original_model _ _ MO)|exact (normal_model _ _ MO)|get kids|].
   eapply transitive with (t:=invoke Scope [Succ (f 0);Add (f 7) (f 8)]);[|get R]. unfold invoke;repeat first [assumption|apply reflexive|apply successor_right|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 assert (CX:derives G (context O (Succ (f 0)) (Ext (f 1) a))).
 { eapply ArithmeticContextConstructors.extension;[exact (original_model _ _ MO)|get OP|exact sa|].
   eapply transitive with (t:=invoke Context [Succ (f 0);Ext (f 1) (Add (f 7) (f 8))]);[|get R]. unfold invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 assert (ext:derives G (ArithmeticFusedMixedTelescope.inputs O P N Q m (f 0) (f 1) (f 2) (f 3) (f 4) a (f 6) (f 11))).
 { unfold ArithmeticFusedMixedTelescope.inputs;do 15 (apply and_intro;[first [assumption|get R|get OP|get OLD]|]);get F. }
 pose proof (ArithmeticFusedMixedTelescope.append _ _ _ _ _ _ _ _ _ _ _ _ _ _ ext) as EX.
 pose proof (and_left _ _ _ EX) as JE;pose proof (and_left _ _ _ JE) as SE.
 pose proof (ArithmeticTypedDestinationCarriers.worker G K N EnvScope [f 2;Succ (f 0);Ext (f 4) (f 6)] MK MN ltac:(get HP) ltac:(get HP) SE) as SN.
 pose proof (ArithmeticTypedDestinationCarriers.worker G K N EnvShift [f 4;f 5] MK MN ltac:(get HP) ltac:(get HP) ltac:(get OP)) as SM.
 pose proof (ArithmeticHereditaryNormalOperations.lifted_normal G K (f 2) (f 4) (f 5) MK (transitive _ _ _ _ bn bk) ltac:(get R) ltac:(get EB) ltac:(get OP)) as EN.
 assert (BN:derives G (Le (Succ (f 0)) (ArithmeticIdentityReplaceSetup.normal_bound I))).
 { eapply transitive with (t:=normal_bound O);[|get RP]. exact (ArithmeticDiscreteOrder.reflects _ _ _
 (ArithmeticCheckerFacts.field_bound G (normal_table O) (Succ (normal_bound O)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ (f 0);b] 0 ltac:(get F))). }
 apply and_intro;[exact EX|]. apply (ArithmeticFusedSpineOperations.carry G I P O K N (step m f a b c)). unfold ArithmeticFusedSpineOperations.state;cbn [step].
 apply and_intro;[exact CP|apply and_intro].
 - unfold ArithmeticFusedSpineComparison.input;apply and_intro;[unfold ArithmeticFusedRankOneEnvironmentReplay.inputs;do 3 (apply and_intro;[first [assumption|get R]|]);get R|].
   do 3 (apply and_intro;[first [assumption|get R]|]);exact BN.
 - apply and_intro;[exact RP|apply and_intro].
   + unfold ArithmeticFusedSpineTrace.input;do 10 (apply and_intro;[first [assumption|get F|get R|get OP|apply scope_cap;assumption]|]);exact vv.
   + apply and_intro;[unfold ArithmeticFusedSpineTrace.input;do 10 (apply and_intro;[first [assumption|get F|get R|get OP|apply scope_cap;assumption]|]);exact cc|].
     do 4 (apply and_intro;[first [assumption|get Z]|]);unfold ArithmeticFusedSpineTyping.observer;do 3 (apply and_intro;[first [assumption|get HP]|]);get HP.
Defined.
End ArithmeticFusedMixedAdvance.
Print Assumptions ArithmeticFusedMixedAdvance.advance.
