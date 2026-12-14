(** Repeated atomic append preserves the actual captured environment, its
    original-arity envelope and its supported rows at one fixed allowance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticWorkerConstructionSetup
 ArithmeticScopeCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentWidth ArithmeticSupportedEnvironmentReamount ArithmeticSupportedAtomicInterpretation
 ArithmeticFusedSpineImages ArithmeticFusedSpineExtension ArithmeticFusedMixedTelescope ArithmeticFusedFutureZeroAppend
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosureBudget ArithmeticFusedClosureStart
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSourceReserve ArithmeticFusedComputedArgument ArithmeticOffsetIdentityBudget
 ArithmeticFusedClosureClassifiers ArithmeticFusedClosureClassifierAppend ArithmeticFusedLookupScopes ArithmeticFusedMixedTelescope ArithmeticFusedFutureSourceReserve.
Module ArithmeticFusedClosureEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation env:=ArithmeticSupportedEnvironmentSyntax.environment.
Local Abbreviation images:=ArithmeticFusedSpineImages.images.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition value_bound G m:derives G (Le (val m) (budget m)).
Proof. eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.variable_carrier|apply ArithmeticFusedClosureBudget.list_bound]. Defined.
Definition state_index_at O S Q N m q k C n D E:=And (stored (val m) q E)
 (And (env O S Q N (budget m) Zero k C n D Zero k C n D E) (images N k E)).
Definition state_at O S Q N m k C n D E:=state_index_at O S Q N m k k C n D E.
Definition state O S Q W m k C n D E:=state_at O S Q (K W) m k C n D E.
Definition enveloped O S Q N m q k C n D E:=And (state_index_at O S Q N m q k C n D E)
 (ArithmeticFusedClosureClassifiers.all O N m q k C n E).
Lemma state_index_at_bounded O S Q N m q k C n D E:bounded (state_index_at O S Q N m q k C n D E).
Proof. unfold state_index_at;apply bounded_and;[apply ArithmeticFusedClosureBudget.stored_bounded|apply bounded_and;
 [apply ArithmeticSupportedEnvironmentSyntax.environment_bounded|apply ArithmeticFusedSpineImages.images_bounded]]. Qed.
Lemma state_at_bounded O S Q N m k C n D E:bounded (state_at O S Q N m k C n D E).
Proof. apply state_index_at_bounded. Qed.
Lemma state_bounded O S Q W m k C n D E:bounded (state O S Q W m k C n D E).
Proof. apply state_at_bounded. Qed.
Lemma state_index_at_ren O S Q N m q k C n D E f:rename_formula f (state_index_at O S Q N m q k C n D E)=
 state_index_at (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_parameters f N)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold state_index_at;cbn [rename_formula];rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren,
 ArithmeticSupportedEnvironmentSyntax.environment_rename,ArithmeticFusedAtomicAppendBudget.budget_ren,ArithmeticFusedSpineImages.images_ren;reflexivity. Qed.
Lemma state_at_ren O S Q N m k C n D E f:rename_formula f (state_at O S Q N m k C n D E)=
 state_at (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_parameters f N)
 (rename_term f m) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. apply state_index_at_ren. Qed.
Lemma state_ren O S Q W m k C n D E f:rename_formula f (state O S Q W m k C n D E)=
 state (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (rename_term f m) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold state;rewrite state_at_ren;reflexivity. Qed.
Lemma enveloped_bounded O S Q N m q k C n D E:bounded (enveloped O S Q N m q k C n D E).
Proof. apply bounded_and;[apply state_index_at_bounded|apply ArithmeticFusedClosureClassifiers.all_bounded]. Qed.
Lemma enveloped_ren O S Q N m q k C n D E f:rename_formula f (enveloped O S Q N m q k C n D E)=enveloped
 (rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_parameters f N) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold enveloped;cbn [rename_formula];rewrite state_index_at_ren,ArithmeticFusedClosureClassifiers.all_ren;reflexivity. Qed.
Lemma state_index_at_sub O S Q N m q k C n D E f:subst_formula f (state_index_at O S Q N m q k C n D E)=state_index_at
 (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_parameters f N) (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold state_index_at;cbn [subst_formula];rewrite ArithmeticFusedClosureBudget.stored_sub,ArithmeticFusedAtomicAppendBudget.sibling_sub,
 ArithmeticSupportedEnvironmentSyntax.environment_subst,ArithmeticFusedAtomicAppendBudget.budget_sub,ArithmeticFusedSpineImages.images_sub;reflexivity. Qed.
Lemma enveloped_sub O S Q N m q k C n D E f:subst_formula f (enveloped O S Q N m q k C n D E)=enveloped
 (subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_parameters f N) (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C)
 (subst_term f n) (subst_term f D) (subst_term f E).
Proof. unfold enveloped;cbn [subst_formula];rewrite state_index_at_sub,ArithmeticFusedClosureClassifiers.all_sub;reflexivity. Qed.
Definition code_bound G O S Q W m k C n D E (BK:derives G (Le k m)) (H:derives G (state O S Q W m k C n D E)):
 derives G (Le E (budget m)).
Proof. exact (ArithmeticFusedClosureBudget.bound _ m k E BK (and_left _ _ _ H)). Defined.
Definition from_start G O S Q W m k C t T d D u V E a IT
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q)))
 (H:derives G (ArithmeticFusedClosureStart.point O S Q W m k C t T d D u V E)):
 derives G (state O S (ArithmeticTypingOffsetReamount.at_amount Q a IT) W m k C (Add k d) D E).
Proof.
 pose proof (and_left _ _ _ H) as HE.
 apply and_intro;[getH (and_right _ _ _ H)|apply and_intro;[|getH HE]].
 eapply ArithmeticSupportedEnvironmentReamount.environment;[exact HA|].
 eapply ArithmeticSupportedEnvironmentWidth.environment;
 [apply ArithmeticFusedAtomicAppendBudget.original|eapply and_left;exact HE].
Defined.
Definition enveloped_from_start G O S Q W m k C t T d D u V E a IT
 (MK:derives G (conditions (K W))) (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q)))
 (H:derives G (ArithmeticFusedClosureStart.point O S Q W m k C t T d D u V E)):
 derives G (enveloped O S (ArithmeticTypingOffsetReamount.at_amount Q a IT) (K W) m k k C (Add k d) D E).
Proof.
 apply and_intro;[exact (from_start G O S Q W m k C t T d D u V E a IT HA H)|].
 eapply (ArithmeticFusedClosureClassifiers.initial G O S Q (K W) m m k k C (Add k d) D E);
 [exact MK|eapply and_left;eapply and_left;exact H|apply ArithmeticFusedAtomicAppendBudget.sibling].
Defined.
Section IndexedAppend.
Import ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Context (mode:bool) (G:list formula) (P:parameters) (O:ArithmeticHereditaryNormalSetup.parameters)
 (S:ArithmeticTypingOffsetParameters.parameters) (k C E A u V q:term).
Let m:=ceiling P.
Let W:=construction P.
Let Q:=prefixes P.
Let n:=depth P.
Let D:=context P.
Let J:=target P.
Variables (M:derives G (initial P)) (MO:derives G (ArithmeticHereditaryNormalSetup.conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (BI:derives G (Le (worker_bound (K W)) (ArithmeticTypingOffsetParameters.src_bound Q)))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q) (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;D]))
 (WF:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q) (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (BQ:derives G (Le (Succ q) m))
 (HE:derives G (state_index_at O S Q (K W) m q k C n D E))
 (CX:derives G (if mode then And (Le (Succ k) m) (ArithmeticFusedMixedTelescope.lookup_scopes O (K W) (Succ k) (ext C A))
 else ArithmeticFusedMixedTelescope.context O (Succ k) (ext C A)))
 (RA:derives G (replaced (K W) Zero n E A V))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom P u V)) (BV:derives G (Le V (val m))).
Definition inputs_index_for:derives G (ArithmeticFusedMixedTelescope.inputs_for mode O W J J (budget m) k C n D E A u V).
Proof.
 pose proof (and_left _ _ _ M) as R;pose proof (and_left _ _ _ R) as FX.
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (getH FX).
 assert (SO:derives G (Le (syntax_bound O) m)) by (eapply transitive;[apply ArithmeticOffsetIdentityBudget.syntax_price|exact PA]).
 assert (BK:derives G (Le (Succ k) m)).
 { destruct mode;[eapply and_left;exact CX|eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [Succ k;ext C A] 0 CX)|exact SO]]. }
 assert (SG:derives G (if mode then ArithmeticFusedMixedTelescope.lookup_scopes O (K W) (Succ k) (ext C A)
 else ArithmeticFusedMixedTelescope.context O (Succ k) (ext C A))).
 { destruct mode;[eapply and_right;exact CX|exact CX]. }
 assert (BN:derives G (Le n m)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|getH R]).
 assert (SF:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (K W)))).
 { eapply transitive with (t:=ArithmeticScopeCarrier.scope_limit (ArithmeticFusedFutureSourceReserve.visible O));
   [apply ArithmeticScopeCarrier.field_limit;apply ArithmeticDigitBounds.extend_left|].
   eapply transitive;[apply ArithmeticFusedFutureSourceReserve.scope|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact PA|eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|getH RR]]. }
 assert (RF:derives G (ArithmeticSupportedAtomicInterpretation.frame Q J (budget m) n D Zero n D)).
 { eapply ArithmeticFusedComputedArgument.context_frame;[getH R|exact (ArithmeticFusedComputedArgument.append_source _ P M BI)|exact SC|exact WF]. }
 assert (ENV:derives G (ArithmeticJointEnvironment.environment O (K W) J (budget m) Zero k C n D E)).
 { eapply ArithmeticSupportedAtomicInterpretation.environment;[exact RF|getH HE|getH HE]. }
 pose proof (ArithmeticFusedClosureBudget.step _ m q E u BQ (and_left _ _ _ HE) (and_left _ _ _ ARG)) as EX.
 assert (VB:derives G (Le V (budget m))) by (eapply transitive;[exact BV|apply value_bound]).
 assert (UB:derives G (Le u (budget m))) by (eapply transitive;[eapply and_left;exact ARG|apply value_bound]).
 assert (AF:derives G (ArithmeticFusedMixedTelescope.field (K W) J n D u V)).
 { apply and_intro;[eapply ArithmeticSupportedAtomicInterpretation.typed;[exact RF|exact UB|exact VB|getH ARG]|getH ARG]. }
 unfold ArithmeticFusedMixedTelescope.inputs_for;do 15 (apply and_intro;
 [first [exact (ArithmeticFusedAtomicAppendBudget.support _ W (maps P) J m FX)|exact MO|exact SF|
 exact (ArithmeticFusedAtomicAppendBudget.lookups _ _ _ _ RR)|exact VB|exact ENV|exact SG|exact AF|getH HE|getH EX|getH ARG|
 solve [eapply transitive;[first [exact SO|exact BK|exact BN]|apply ArithmeticFusedAtomicAppendBudget.original]]]|]);exact RA.
Defined.
Definition append_index_for:derives G (state_index_at O S Q (K W) m (Succ q) (Succ k) (ext C A) n D (ext E u)).
Proof.
 apply and_intro;[exact (ArithmeticFusedClosureBudget.extend _ (val m) q E u (and_left _ _ _ HE) (and_left _ _ _ ARG))|apply and_intro].
 - eapply (ArithmeticFusedFutureZeroAppend.append_for mode _ O W J J S S Q (budget m) k C n D E A u V).
   apply and_intro;[exact inputs_index_for|apply and_intro;[do 2 eapply and_right;getH HE|getH ARG]].
 - eapply ArithmeticFusedSpineImages.append;[exact (ArithmeticFusedMixedTelescope.worker_for mode _ O W J J (budget m) k C n D E A u V inputs_index_for)|getH HE|getH ARG].
Defined.
Definition append_enveloped_for (CB:derives G (ArithmeticFusedClosureClassifiers.all O (K W) m q k C n E)):
 derives G (enveloped O S Q (K W) m (Succ q) (Succ k) (ext C A) n D (ext E u)).
Proof.
 apply and_intro;[exact append_index_for|].
 eapply (ArithmeticFusedClosureClassifierAppend.append_for mode G O W J J S Q (budget m) m q k C n D E A u V).
 apply and_intro;[|apply and_intro;[exact CB|exact BV]].
 apply and_intro;[exact inputs_index_for|apply and_intro;[do 2 eapply and_right;getH HE|getH ARG]].
Defined.
End IndexedAppend.
Definition inputs_index:=inputs_index_for false.
Definition append_index:=append_index_for false.
Definition append_enveloped:=append_enveloped_for false.

(** The actual ORIGINAL body typing pays the source scopes and arity.
    No Context fact in the original small syntax table is needed. *)
Definition append_typed G P O S k C E A u V q body Cod
 (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial P))
 (MO:derives G (conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (ArithmeticFusedFutureWorldEnvironment.ceiling P)))
 (BI:derives G (Le (worker_bound (K (ArithmeticFusedFutureWorldEnvironment.construction P)))
 (ArithmeticTypingOffsetParameters.src_bound (ArithmeticFusedFutureWorldEnvironment.prefixes P))))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table (ArithmeticFusedFutureWorldEnvironment.prefixes P))
 (Succ (ArithmeticTypingOffsetParameters.scope_bound (ArithmeticFusedFutureWorldEnvironment.prefixes P))) Context
 [ArithmeticFusedFutureWorldEnvironment.depth P;ArithmeticFusedFutureWorldEnvironment.context P]))
 (WF:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (ArithmeticFusedFutureWorldEnvironment.prefixes P))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (ArithmeticFusedFutureWorldEnvironment.prefixes P)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf)
 [ArithmeticFusedFutureWorldEnvironment.depth P;ArithmeticFusedFutureWorldEnvironment.context P]))
 (BQ:derives G (Le (Succ q) (ArithmeticFusedFutureWorldEnvironment.ceiling P)))
 (HE:derives G (state_index_at O S (ArithmeticFusedFutureWorldEnvironment.prefixes P)
 (K (ArithmeticFusedFutureWorldEnvironment.construction P)) (ArithmeticFusedFutureWorldEnvironment.ceiling P) q k C
 (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) E))
 (BT:derives G (typing O (Succ k) (ext C A) body Cod))
 (RA:derives G (replaced (K (ArithmeticFusedFutureWorldEnvironment.construction P)) Zero
 (ArithmeticFusedFutureWorldEnvironment.depth P) E A V))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom P u V))
 (BV:derives G (Le V (val (ArithmeticFusedFutureWorldEnvironment.ceiling P))))
 (CB:derives G (ArithmeticFusedClosureClassifiers.all O (K (ArithmeticFusedFutureWorldEnvironment.construction P))
 (ArithmeticFusedFutureWorldEnvironment.ceiling P) q k C (ArithmeticFusedFutureWorldEnvironment.depth P) E)):
 derives G (enveloped O S (ArithmeticFusedFutureWorldEnvironment.prefixes P) (K (ArithmeticFusedFutureWorldEnvironment.construction P))
 (ArithmeticFusedFutureWorldEnvironment.ceiling P) (Succ q) (Succ k) (ext C A)
 (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P) (ext E u)).
Proof.
 pose (m:=ArithmeticFusedFutureWorldEnvironment.ceiling P).
 pose (W:=ArithmeticFusedFutureWorldEnvironment.construction P).
 assert (RR:derives G (ArithmeticFusedRankOneReplaySyntax.room (ArithmeticFusedFutureWorldEnvironment.target P) (K W) m))
 by (getH (and_left _ _ _ (and_left _ _ _ M))).
 assert (CX:derives G (And (Le (Succ k) m) (ArithmeticFusedMixedTelescope.lookup_scopes O (K W) (Succ k) (ext C A)))).
 { apply and_intro.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [Succ k;ext C A;body;Cod] 0 BT)|].
     eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|exact PA]].
   - exact (ArithmeticFusedLookupScopes.of_typing G O (K W) m (Succ k) (ext C A) body Cod MO ltac:(getH RR) PA ltac:(getH RR) BT). }
 exact (append_enveloped_for true G P O S k C E A u V q M MO PA BI SC WF BQ HE CX RA ARG BV CB).
Defined.
Section Append.
Import ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Context (G:list formula) (P:parameters) (O:ArithmeticHereditaryNormalSetup.parameters)
 (S:ArithmeticTypingOffsetParameters.parameters) (k C E A u V:term).
Let m:=ceiling P.
Let W:=construction P.
Let Q:=prefixes P.
Let n:=depth P.
Let D:=context P.
Let J:=target P.
Variables (M:derives G (initial P)) (MO:derives G (ArithmeticHereditaryNormalSetup.conditions O))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (BI:derives G (Le (worker_bound (K W)) (ArithmeticTypingOffsetParameters.src_bound Q)))
 (SC:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q) (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;D]))
 (WF:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q) (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (HE:derives G (state O S Q W m k C n D E))
 (CX:derives G (ArithmeticFusedMixedTelescope.context O (Succ k) (ext C A)))
 (RA:derives G (replaced (K W) Zero n E A V))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom P u V)) (BV:derives G (Le V (val m))).
Definition index_room:derives G (Le (Succ k) m).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ [Succ k;ext C A] 0 CX)|].
 eapply transitive;[apply ArithmeticOffsetIdentityBudget.syntax_price|exact PA]. Defined.
Definition inputs:derives G (ArithmeticFusedMixedTelescope.inputs O W J J (budget m) k C n D E A u V).
Proof. eapply inputs_index with (P:=P) (q:=k);first [eassumption|exact index_room]. Defined.
Definition append:derives G (state O S Q W m (Succ k) (ext C A) n D (ext E u)).
Proof. eapply append_index with (P:=P) (q:=k);first [eassumption|exact index_room]. Defined.
End Append.
End ArithmeticFusedClosureEnvironment.
Print Assumptions ArithmeticFusedClosureEnvironment.from_start.
Print Assumptions ArithmeticFusedClosureEnvironment.inputs.
Print Assumptions ArithmeticFusedClosureEnvironment.append.
Print Assumptions ArithmeticFusedClosureEnvironment.append_index.
Print Assumptions ArithmeticFusedClosureEnvironment.enveloped_from_start.
Print Assumptions ArithmeticFusedClosureEnvironment.append_enveloped.
Print Assumptions ArithmeticFusedClosureEnvironment.append_typed.
