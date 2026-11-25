(** Recover the atomic argument from the actual computed child and retained
    original typing. Compact scope is derived, not stored as an extra invariant. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingScopes
 ArithmeticTypedModelSyntax ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticWorkerConstructionSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentTotality
 ArithmeticOffsetEnvironmentZero ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureOffsetNormals ArithmeticFusedFutureOffsetEntries ArithmeticFusedFutureEnvironmentStep
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureObserverChoice ArithmeticFusedMixedSubstitutions
 ArithmeticFusedFutureSourceReserve ArithmeticOffsetIdentityBudget ArithmeticFusedAtomicAppendBudget ArithmeticFusedRankOneReplaySyntax
 ArithmeticPrefixTypingSupport ArithmeticFusedZeroSelection ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticTypingOffsetOrigin ArithmeticHereditaryNaturalitySetup
 ArithmeticSupportedAtomicInterpretation ArithmeticSupportedEnvironmentFrame ArithmeticTypedOffsetPrefixRebase ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticFusedFutureTyping ArithmeticFixedOriginInterpretation ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup
 ArithmeticNormalizedProgram ArithmeticStructuralCallBounds ArithmeticDigitBounds ArithmeticScopeModelRecovery
 ArithmeticOffsetIdentityAppend ArithmeticFusedMixedTelescope ArithmeticFusedSpineExtension ArithmeticBinaryConstructors StructuralCodes
 ArithmeticOffsetIdentityLocalAppend ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticTypedOffsetPrefix.
Module ArithmeticFusedComputedArgument.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation K P:=(ArithmeticWorkerConstructionSetup.source (construction P)).
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in getH T].
Definition normal_start G P (M:derives G (initial P)):
 derives G (ArithmeticFusedFutureOffsetNormals.start (frame P Zero Zero Zero Zero)).
Proof. pose proof (and_left _ _ _ M) as R;apply and_intro;[getH R|apply and_intro;[getH R|apply and_intro;getH M]]. Defined.
Definition compact_scope G P (M:derives G (initial P)):
 derives G (scoped (K P) (depth P) (arity P) (env P)).
Proof.
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions (maps P))) by (getH (and_left _ _ _ (and_left _ _ _ M))).
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite initial_ren in PM.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total _ (maps P) Zero (depth P) (arity P) (env P) ML (zero _ _) ltac:(getH M))|].
 unfold shift_formula;rewrite scoped_rename.
 pose (P':=ren Datatypes.S P).
 match goal with |-derives ?H _=>assert (IM:derives H (initial P')) by (apply under;exact PM) end.
 match goal with |-derives ?H _=>assert (OUT:derives H (ArithmeticOffsetEnvironmentBridge.output (maps P') Zero (depth P') (arity P') (env P') (Var 0))) end.
 { eapply and_right;apply here. }
 pose proof (ArithmeticFusedFutureOffsetNormals.scope _ (frame P' Zero Zero Zero Zero) Zero (Var 0) (normal_start _ P' IM) OUT) as SC.
 assert (MP:derives _ (ArithmeticOffsetEnvironmentSetup.conditions (maps P'))) by (getH (and_left _ _ _ (and_left _ _ _ IM))).
 pose proof (ArithmeticOffsetEnvironmentZero.zero_identity _ (maps P') (env P') (Var 0) MP ltac:(getH OUT)) as EQ.
 eapply ArithmeticFactTransport.transport;[|exact SC].
 split;[apply arithmetic,addition_zero|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]].
Defined.
Definition original_scope_for (classifier:bool) G P O t T (M:derives G (initial P)) (MO:derives G (conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (ceiling P)))
 (TY:derives G (typing O (arity P) (domain P) t T)):
 derives G (And (Le (if classifier then T else t) (ceiling P))
 (ArithmeticCheckerFacts.fact (syntax_table (K P)) (Succ (syntax_bound (K P))) ArithmeticCheckerProgram.Scope [arity P;if classifier then T else t])).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ M)) as FX.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH FX).
 assert (MK:derives G (conditions (K P))) by (getH RR).
 assert (BS:derives G (Le (ArithmeticFusedFutureSourceReserve.bound O) (ceiling P))) by
 (eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|exact PA]).
 assert (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (ArithmeticFusedFutureSourceReserve.visible O)) (syntax_bound (K P)))).
 { eapply transitive;[apply ArithmeticFusedFutureSourceReserve.scope|].
   eapply transitive;[exact BS|eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|getH RR]]. }
 assert (CN:derives G (Le (ArithmeticNormalCallBounds.both_head (ArithmeticFusedFutureSourceReserve.visible O)
 (ArithmeticFusedFutureSourceReserve.visible O)) (normal_bound (K P)))).
 { eapply transitive;[apply ArithmeticFusedFutureSourceReserve.classifier|].
   eapply transitive;[exact BS|eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|getH RR]]. }
 apply and_intro.
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;destruct classifier;
   [exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [arity P;domain P;t;T] 3 TY)|exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [arity P;domain P;t;T] 2 TY)]|].
   eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|exact BS].
 - pose proof (ArithmeticTypingScopes.typing_scopes G (normal_bound O) (syntax_bound O) (syntax_bound (K P)) (normal_bound (K P))
   (syntax_table O) (syntax_table (K P)) (normal_table O) (normal_table (K P)) (arity P) (domain P) t T
   CS CN (original_model _ _ MO) (original_model _ _ MK) (normal_model _ _ MO) (normal_model _ _ MK) TY) as SC;destruct classifier;getH SC.
Defined.
Definition original_scope:=original_scope_for false.
Definition original_classifier_scope:=original_scope_for true.
Definition value G P t u (M:derives G (initial P))
 (ST:derives G (And (Le t (ceiling P))
 (ArithmeticCheckerFacts.fact (syntax_table (K P)) (Succ (syntax_bound (K P))) ArithmeticCheckerProgram.Scope [arity P;t])))
 (RE:derives G (replaced (K P) (Succ Zero) (depth P) (env P) t u)):
 derives G (And (Le u (ArithmeticFusedRankOneReplaySyntax.sibling (ceiling P)))
 (And (ArithmeticCheckerFacts.fact (syntax_table (K P)) (Succ (syntax_bound (K P))) ArithmeticCheckerProgram.Scope [depth P;u])
 (ArithmeticHereditaryNormalSyntax.normal (K P) (depth P) u))).
Proof.
 pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as FX.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH FX).
 assert (MK:derives G (conditions (K P))) by (getH RR).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions (maps P))) by (getH FX).
 assert (BN:derives G (Le (depth P) (ceiling P))).
 { eapply transitive with (t:=Add (depth P) (ArithmeticTypingOffsetParameters.amount (prefixes P)));
   [apply ArithmeticAdditionCancellation.extend_right|getH R]. }
 pose proof (ArithmeticOffsetEnvironmentBridge.zero_fact _ (maps P) (depth P) (arity P) (env P) ML ltac:(getH M)) as ZE.
 assert (BE:derives G (Le (env P) (ceiling P))) by (eapply transitive;
 [exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ Zero (env P) (env P) 2 ZE)|getH R]).
 exact (ArithmeticFusedAtomicAppendBudget.result _ (K P) (ceiling P) (arity P) (depth P) (env P) t u
 MK (and_right _ _ _ ST) (compact_scope _ P M) ltac:(getH M) BN BE (and_left _ _ _ ST) RE).
Defined.
Definition classifier G P O t T u V (M:derives G (initial P)) (MO:derives G (conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (ceiling P)))
 (TY:derives G (typing O (arity P) (domain P) t T))
 (CH:derives G (ArithmeticFusedFutureComputedEntry.joined P t T u V)):
 derives G (And (Le V (ArithmeticFusedRankOneReplaySyntax.sibling (ceiling P)))
 (And (ArithmeticCheckerFacts.fact (syntax_table (K P)) (Succ (syntax_bound (K P))) ArithmeticCheckerProgram.Scope [depth P;V])
 (ArithmeticHereditaryNormalSyntax.normal (K P) (depth P) V))).
Proof.
 eapply (value _ P T V);[exact M|exact (original_classifier_scope _ P O t T M MO PA TY)|].
 eapply and_left;eapply and_left;do 2 eapply and_right;exact CH.
Defined.
Definition atom P u V:=And (Le u (ArithmeticFusedRankOneReplaySyntax.sibling (ceiling P)))
 (And (ArithmeticCheckerFacts.fact (syntax_table (K P)) (Succ (syntax_bound (K P))) ArithmeticCheckerProgram.Scope [depth P;u])
 (And (ArithmeticHereditaryNormalSyntax.normal (K P) (depth P) u)
 (And (Not (lambda u)) (ArithmeticPrefixTypingSupport.support (prefixes P) (budget (ceiling P))
 (depth P) (context P) Zero (depth P) (context P) u V)))).
Definition computed G P O t T u V (M:derives G (initial P)) (MO:derives G (conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (ceiling P)))
 (TY:derives G (typing O (arity P) (domain P) t T))
 (CH:derives G (ArithmeticFusedFutureComputedEntry.joined P t T u V))
 (BI:derives G (Le (worker_bound (K P)) (ArithmeticTypingOffsetParameters.src_bound (prefixes P))))
 (SH:derives G (ArithmeticFusedFutureZeroImage.shared (prefixes P) (target P)))
 (CL:derives G (classified (target P) Zero (depth P) (context P) V)):
 derives G (atom P u V).
Proof.
 pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as FX.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH FX).
 pose proof (original_scope _ P O t T M MO PA TY) as ST.
 pose proof (and_left _ _ _ (and_right _ _ _ CH)) as RE.
 pose proof (value _ P t u M ST ltac:(getH RE)) as VA.
 unfold atom;do 3 (apply and_intro;[getH VA|]);apply and_intro.
 - eapply (ArithmeticFusedMixedSubstitutions.rigid _ (target P) (depth P) (context P) u V);
   [getH RR|apply and_intro;getH (and_left _ _ _ CH)|exact CL].
 - exact (ArithmeticFusedFutureZeroImage.support_from_input _ P (budget (ceiling P)) t T u V CH BI SH).
Defined.
Definition worker_input G O W w m B h data R0 A q:
 derives G (Le (worker_bound (ArithmeticWorkerConstructionSetup.source W))
 (ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureObserverChoice.prefix_at O W w m B h
 (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport W)) data R0 A q))).
Proof.
 change (derives G (Le (worker_bound (ArithmeticWorkerConstructionSetup.source W))
 (ArithmeticFusedFutureObserverChoice.input_at O W w m B h data))).
 eapply transitive with (t:=ArithmeticFusedFutureObserverChoice.hi W m B);
 [unfold ArithmeticFusedFutureObserverChoice.hi;ArithmeticFusedZeroSelection.pick|].
 eapply transitive with (t:=ArithmeticTypedModelSyntax.syntax_limit (ArithmeticFusedFutureObserverChoice.hi W m B));
 [apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick|
 apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition context_frame G Q J b n D
 (IN:derives G (ArithmeticFusedFutureTyping.interpretation Q J))
 (SB:derives G (Le b (ArithmeticTypingOffsetParameters.src_bound Q)))
 (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [n;D]))
 (WF:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D])):
 derives G (ArithmeticSupportedAtomicInterpretation.frame Q J b n D Zero n D).
Proof.
 pose proof (and_left _ _ _ IN) as MQ.
 assert (DN:derives G (Le n (ArithmeticTypingOffsetParameters.scope_bound Q))) by
 (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D] 0 SC)).
 assert (DD:derives G (Le D (ArithmeticTypingOffsetParameters.scope_bound Q))) by
 (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D] 1 SC)).
 assert (NB:derives G (Le n (ArithmeticTypingOffsetParameters.context_bound Q))) by
 (eapply transitive;[exact DN|exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ MQ)]).
 assert (DB:derives G (Le D (ArithmeticTypingOffsetParameters.context_bound Q))) by
 (eapply transitive;[exact DD|exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ MQ)]).
 assert (BB:derives G (Le b (ArithmeticTypingOffsetParameters.context_bound Q))) by
 (eapply transitive;[exact SB|exact (ArithmeticTypingOffsetModels.source_context_bound _ _ MQ)]).
 apply and_intro;[exact IN|apply and_intro;[apply zero|apply and_intro;[apply symmetry,arithmetic,addition_zero|]]].
 apply and_intro;[exact (ArithmeticTypedOffsetPrefixRebase.initial _ Q n D MQ SC WF)|apply and_intro].
 - eapply transitive;[exact DD|eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_input_bound _ _ MQ)|apply ArithmeticDigitBounds.extend_left]].
 - eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_head_capacity _ _ MQ)].
   unfold ArithmeticSupportedEnvironmentFrame.typing_limit,ArithmeticNormalizedProgram.query.
   repeat first [exact NB|exact DB|exact BB|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition append_source G P (M:derives G (initial P))
 (BI:derives G (Le (worker_bound (K P)) (ArithmeticTypingOffsetParameters.src_bound (prefixes P)))):
 derives G (Le (budget (ceiling P)) (ArithmeticTypingOffsetParameters.src_bound (prefixes P))).
Proof.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room (target P) (K P) (ceiling P))) by (getH (and_left _ _ _ (and_left _ _ _ M))).
 eapply transitive;[|exact BI].
 eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_size|].
 eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.raw_price|getH RR].
Defined.
Section AppendControls.
Context (G:list formula) (O U J:ArithmeticHereditaryNormalSetup.parameters)
 (W:ArithmeticWorkerConstructionSetup.parameters) (L:ArithmeticOffsetEnvironmentSetup.parameters)
 (Q:ArithmeticTypingOffsetParameters.parameters) (m v k B E n C A d D u V:term).
Let P:=Parameters W L Q U J m v k B (Add n d) D E.
Variables (M:derives G (initial P))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (BI:derives G (Le (worker_bound (ArithmeticWorkerConstructionSetup.source W)) (ArithmeticTypingOffsetParameters.src_bound Q)))
 (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [Add n d;D]))
 (WF:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Add n d;D]))
 (CX:derives G (ArithmeticFusedMixedTelescope.context O (Succ n) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend C A)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal O n A))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d A V))
 (ARG:derives G (atom P u V)).
Definition controls:derives G (ArithmeticOffsetIdentityAppend.controls O W L Q J J (budget m) n C A d D u V).
Proof.
 pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as FX.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (ArithmeticWorkerConstructionSetup.source W) m)) by (getH FX).
 assert (RF:derives G (ArithmeticSupportedAtomicInterpretation.frame Q J (budget m) (Add n d) D Zero (Add n d) D)).
 { eapply context_frame;[getH R|exact (append_source _ P M BI)|exact SC|exact WF]. }
 assert (SW:derives G (ArithmeticFusedSpineExtension.support W J (budget m))) by
 (exact (ArithmeticFusedAtomicAppendBudget.support _ W L J m FX)).
 assert (SO:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O))
 (syntax_bound (ArithmeticWorkerConstructionSetup.source W)))).
 { eapply transitive with (t:=ArithmeticScopeCarrier.scope_limit (ArithmeticFusedFutureSourceReserve.visible O));
   [apply ArithmeticScopeCarrier.field_limit;apply ArithmeticDigitBounds.extend_left|].
   eapply transitive;[apply ArithmeticFusedFutureSourceReserve.scope|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact PA|eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|getH RR]]. }
 assert (EB:derives G (Le (ArithmeticCheckerProgram.binary StructuralCodes.GExtend (ArithmeticOffsetEnvironmentSetup.map_bound L) u) (budget m))) by
 (eapply ArithmeticFusedAtomicAppendBudget.append;[getH R|getH ARG]).
 unfold ArithmeticOffsetIdentityAppend.controls;do 10 (apply and_intro;[first [exact RF|exact SW|exact SO|exact EB|exact CX|exact NA|exact OV|getH ARG]|]);getH ARG.
Defined.
End AppendControls.
Section SelectedAppend.
Context (G:list formula) (O Z U U0 J:ArithmeticHereditaryNormalSetup.parameters)
 (W:ArithmeticWorkerConstructionSetup.parameters) (L:ArithmeticOffsetEnvironmentSetup.parameters)
 (P S:ArithmeticTypingOffsetParameters.parameters)
 (w credit h v k B E n C head HT A d D t T u V a IT:term).
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let Q:=ArithmeticTypingOffsetReamount.at_amount P a IT.
Let F:=Parameters W L Q U J m v k B (Add n d) D E.
Variables (MO:derives G (conditions O)) (MZ:derives G (conditions Z))
 (FC:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (CH:derives G (ArithmeticFusedFutureObserverChoice.chosen U0 W P J w m credit h))
 (PO:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) w))
 (PZ:derives G (Le (ArithmeticOffsetIdentityBudget.reserve Z) w))
 (TH:derives G (typing O n C head HT)) (TT:derives G (typing Z k B t T))
 (BD:derives G (Le d h)) (PF:derives G (ArithmeticTypedOffsetPrefix.state P n C d D))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (M:derives G (initial F))
 (CI:derives G (ArithmeticFusedFutureComputedEntry.joined F t T u V))
 (BI:derives G (Le (worker_bound (ArithmeticWorkerConstructionSetup.source W)) (ArithmeticTypingOffsetParameters.src_bound P)))
 (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table P)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) ArithmeticCheckerProgram.Context [Add n d;D]))
 (CX:derives G (ArithmeticFusedMixedTelescope.context O (Succ n) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend C A)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal O n A))
 (OV:derives G (ArithmeticTypingOffsetOrigin.offset P Zero d A V))
 (CL:derives G (classified J Zero (Add n d) D V)).
Definition append:derives G (ArithmeticOffsetIdentityAppend.result O S Q W (budget m) n C A d D).
Proof.
 assert (WM:derives G (Le w m)) by (unfold m,ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick).
 assert (ZO:derives G (Le (ArithmeticOffsetIdentityBudget.reserve Z) m)) by (eapply transitive;[exact PZ|exact WM]).
 assert (SH:derives G (ArithmeticFusedFutureZeroImage.shared Q J)).
 { pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as SH0.
   assert (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q)) by (getH (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ M)))).
   apply and_intro;[exact MQ|exact (and_right _ _ _ SH0)]. }
 pose proof (computed _ F Z t T u V M MZ ZO TT CI BI SH CL) as ARG.
 eapply (ArithmeticOffsetIdentityLocalAppend.funded _ O U0 W L P J S w credit h n C head HT A d D u V a IT);
 [exact MO|exact FC|exact CH|exact PO|exact TH|exact BD|exact PF|exact HA|].
 eapply (controls _ O U J W L Q m v k B E n C A d D u V);
 [exact M|eapply transitive;[exact PO|exact WM]|exact BI|exact SC|
 eapply and_left;eapply and_right;eapply and_right;exact PF|exact CX|exact NA|exact OV|exact ARG].
Defined.
End SelectedAppend.
End ArithmeticFusedComputedArgument.
Print Assumptions ArithmeticFusedComputedArgument.compact_scope.
Print Assumptions ArithmeticFusedComputedArgument.computed.
Print Assumptions ArithmeticFusedComputedArgument.classifier.
Print Assumptions ArithmeticFusedComputedArgument.worker_input.
Print Assumptions ArithmeticFusedComputedArgument.context_frame.
Print Assumptions ArithmeticFusedComputedArgument.controls.
Print Assumptions ArithmeticFusedComputedArgument.append.
