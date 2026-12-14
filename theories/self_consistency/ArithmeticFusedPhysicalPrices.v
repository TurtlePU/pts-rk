(** The existing physical frame pays the depth and code price of both
    retained computed witnesses, before any terminal insertion is queried. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypingScopes ArithmeticJointApplicationBounds
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureWindow ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureLiftedBudget ArithmeticFusedZeroBinderBudget
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFuturePhysicalChild
 ArithmeticFusedFutureObserverChoice ArithmeticFusedZeroSelection ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedRetainedCodeBound ArithmeticFusedRankOneReplaceBound ArithmeticFusedEnvironmentWidth.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticParallelPassBudget ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneResetReplay
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameAnchor
 ArithmeticFusedFuturePhysicalAssembly ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation
 ArithmeticSingleReadbackInput ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticStructuralCallBounds ArithmeticFusedFutureAnchor ArithmeticFusedPhysicalBinder ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureEntry ArithmeticFusedFutureInsertionBinder StructuralCodes.
Module ArithmeticFusedPhysicalPrices.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation allowance s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Definition prefix_bound s:=ArithmeticFusedFutureObserverChoice.context_head (width s) (duration s)
 (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
Definition scope_bound s:=invoke Scope [allowance s;allowance s].
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Let started:=R.facts ready R.Started.
Let funded:=R.facts ready R.Funding.
Let mp:=ArithmeticFusedFutureWindow.prefix G s v started.
Let mk:=ArithmeticWorkerConstructionSetup.source_conditions G (worker s) ltac:(field funded).
Let profile:=R.facts ready R.Profile.
Let floor:=R.facts ready R.SourceFloor.
Let replay:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s)
 (bound s) (arity v) (domain v) (depth v) (env v)):=ltac:(field started).
Definition width_cover:derives G (Le w (width s)).
Proof. rewrite (R.width_eq ready);unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data;
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition bound_cover:derives G (Le (width s) (bound s)).
Proof. rewrite (R.bound_eq ready);unfold ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick. Defined.
Definition physical_depth p (within:derives G (Le p (remaining v))):derives G (Le (Add (depth v) p) (bound s)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ started)))) as frame0.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0)))) as prefix.
 eapply transitive with (t:=Add (width s) (duration s)).
 - eapply left_equality.
   + apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition;[field prefix|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative].
   + apply ArithmeticAdditionOrder.monotone;[field started|].
     eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|field started].
 - rewrite (R.bound_eq ready);unfold ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick.
Defined.
Definition amount p (within:derives G (Le p (remaining v))):derives G (Le p (Q.amount (target s))).
Proof. change (derives G (Le p (duration s)));eapply transitive;[exact within|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|field started]. Defined.
Definition allowance_prefix:derives G (Le (allowance s) (prefix_bound s)).
Proof.
 assert (av:derives G (Le (allowance s) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s)))).
 { apply ArithmeticAdditionOrder.monotone;[apply ArithmeticFusedAtomicAppendBudget.visible|].
   pose proof (ArithmeticParallelPassBudget.expression_monotone (ArithmeticWorkerBodyRankOneResult.code (Var 0)) G
    (fun _=>bound s) (fun _=>ArithmeticFusedRankOneReplaySyntax.visible (bound s))
    (fun _=>ArithmeticFusedAtomicAppendBudget.visible G (bound s))) as mono.
   rewrite !ArithmeticWorkerBodyRankOneResult.code_subst in mono;exact mono. }
 eapply transitive;[exact av|].
 eapply transitive with (t:=ArithmeticFusedAtomicAppendBudget.budget (bound s));
   [unfold ArithmeticFusedAtomicAppendBudget.budget,ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick|].
 eapply transitive;[exact (ArithmeticFusedCapturedNumerics.allowance_worker G s ltac:(field replay))|].
 eapply transitive with (t:=worker_bound (physical s));[field (and_left _ _ _ replay)|].
 eapply transitive;[|exact (ArithmeticCallBounds.call_field G Context
   [Add (width s) (duration s);ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)] 1)].
 eapply ArithmeticFusedFutureFrameAnchor.worker_bound;field started.
Defined.
Definition allowance_price:derives G (Le (allowance s) (price s)).
Proof. rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Definition scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity (scope_bound s)) (Q.src_bound (target s))).
Proof. apply ArithmeticFusedFutureGuardedQuotation.credit;rewrite (R.price_eq ready).
 unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Definition normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (scope_bound s)) (Q.src_bound (target s))).
Proof. apply ArithmeticFusedFutureGuardedQuotation.credit.
 eapply transitive;[apply ArithmeticSingleReadbackInput.quotation_cover|].
 rewrite (R.price_eq ready);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Local Ltac original_floor:=eapply transitive;[|exact floor];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick.
Local Ltac small_room:=eapply transitive;[original_floor|eapply transitive;[exact width_cover|field funded]].
Definition source_scopes t A (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t A)):
 derives G (And (fact (syntax_table (K s)) (Succ (syntax_bound (K s))) Scope [arity v;t])
   (fact (syntax_table (K s)) (Succ (syntax_bound (K s))) Scope [arity v;A])).
Proof.
 assert (ms:derives G (conditions (classifier s))) by (field started).
 eapply and_right;exact (ArithmeticTypingScopes.typing_scopes G (normal_bound (classifier s)) (syntax_bound (classifier s))
 (syntax_bound (K s)) (normal_bound (K s)) (syntax_table (classifier s)) (syntax_table (K s))
 (normal_table (classifier s)) (normal_table (K s)) (arity v) (domain v) t A
 ltac:(small_room) ltac:(small_room) (original_model _ _ ms) (original_model _ _ mk)
 (normal_model _ _ ms) (normal_model _ _ mk) typed).
Defined.
Definition source_bound t A i (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t A)):
 derives G (Le (nth i [arity v;domain v;t;A] Zero) (bound s)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [arity v;domain v;t;A] i typed)|].
 eapply transitive;[original_floor|eapply transitive;[exact width_cover|exact bound_cover]]. Defined.
Definition output t u p j y
 (source_scope:derives G (fact (syntax_table (K s)) (Succ (syntax_bound (K s))) Scope [arity v;t]))
 (bt:derives G (Le t (bound s)))
 (run:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) (Succ Zero) (depth v) (env v) t u))
 (within:derives G (Le p (remaining v))) (cutoff:derives G (Le j (depth v)))
 (shifted:derives G (ArithmeticTypingOffsetOrigin.offset (target s) j p u y)):
 derives G (Le y (allowance s)).
Proof.
 assert (nu:derives G (ArithmeticHereditaryNormalSyntax.normal (K s) (depth v) u)) by
 (eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact run|field profile]).
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G (K s) (depth v) u mk
 (ArithmeticJointApplicationBounds.worker_field _ _ ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;t;u] 1 run)
 (ArithmeticJointApplicationBounds.worker_field _ _ ArithmeticHereditaryProgram.Replace [Succ Zero;depth v;env v;t;u] 4 run) nu) as scope_u.
 eapply transitive;[eapply (ArithmeticFusedRetainedCodeBound.bound G (target s) (syntax_bound (K s)) (syntax_table (K s))
 (worker_bound (K s)) (worker_table (K s)) (bound s) (depth v) (arity v) (env v) t u p j y)|apply ArithmeticDigitBounds.extend_left].
 unfold ArithmeticFusedRetainedCodeBound.input;apply and_intro.
 - unfold ArithmeticFusedRankOneReplaceBound.input;
   repeat first [exact (original_model _ _ mk)|exact (worker_model _ _ mk)|exact source_scope|exact scope_u|exact run|exact bt|field replay|field profile|apply and_intro].
 - apply and_intro;[exact mp|apply and_intro].
   + eapply transitive;[exact (ArithmeticFusedFutureGuardedQuotation.compact_bound G false s)|exact (ArithmeticTypingOffsetModels.source_input_bound G (target s) mp)].
   + repeat first [exact (physical_depth p within)|exact (amount p within)|exact cutoff|exact shifted|apply and_intro].
Defined.
Definition pair t A u V p j y B
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t A))
 (computed:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V))
 (within:derives G (Le p (remaining v))) (cutoff:derives G (Le j (depth v)))
 (su:derives G (ArithmeticTypingOffsetOrigin.offset (target s) j p u y))
 (sv:derives G (ArithmeticTypingOffsetOrigin.offset (target s) j p V B)):
 derives G (And (Le y (allowance s)) (Le B (allowance s))).
Proof.
 pose proof (source_scopes t A typed) as scope.
 apply and_intro.
 - eapply (output t u p j y);[field scope|exact (source_bound t A 2 typed)|
     exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ computed)))|exact within|exact cutoff|exact su].
 - eapply (output A V p j B);[field scope|exact (source_bound t A 3 typed)|
     exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ computed))))|exact within|exact cutoff|exact sv].
Defined.
Definition declaration t A u V p X e y
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t A))
 (computed:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V))
 (prefix:derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) p X e (prefix_bound s)))
 (within:derives G (Le p (remaining v)))
 (shifted:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero p u y)):
 derives G (And
  (fact (Q.src_aux (target s)) (Succ (Q.src_bound (target s)))
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Add (depth v) p;y])
  (fact (Q.scope_table (target s)) (Succ (Q.scope_bound (target s))) Context
   [Succ (Add (depth v) p);binary StructuralCodes.GExtend X y])).
Proof.
 pose proof (output t u p Zero y (and_left _ _ _ (source_scopes t A typed)) (source_bound t A 2 typed)
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ computed))) within (zero _ _) shifted) as price_y.
 eapply (ArithmeticFusedPhysicalBinder.declaration G (target s) (depth v) (context v) p X e (prefix_bound s) u y (scope_bound s));
   [exact prefix|exact (ArithmeticFusedFutureGuardedQuotation.low_normal G s v t A u V started ltac:(field profile) computed)
   |exact shifted| |exact scope_room|exact normal_room|exact (transitive _ _ _ _ price_y allowance_prefix)].
 unfold scope_bound,invoke;repeat first [exact price_y|solve [eapply transitive;[exact (physical_depth p within)|apply ArithmeticAdditionCancellation.extend_right]]
   |apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition terminal t A u V p X e y r d I j Y z g i
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t A))
 (computed:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t A u V))
 (prefix:derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) p X e (prefix_bound s)))
 (within:derives G (Le p (remaining v)))
 (shifted:derives G (ArithmeticTypingOffsetOrigin.offset (target s) Zero p u y))
 (world:derives G (ArithmeticFusedFutureGuardedWorld.world
  (ArithmeticFusedFutureGuardedWorld.Parameters (target s) r e (allowance s)) d I (Add (depth v) p) X j Y))
 (image:derives G (ArithmeticTypingOffsetOrigin.offset (target s) j d y z))
 (grade:derives G (fact (Q.src_original (target s)) (Succ (Q.src_bound (target s))) Natural [g;i]))
 (annotation:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (target s))
  (Add (Add (depth v) p) d) Y z (unary StructuralCodes.TSort g))):
 derives G (ArithmeticFusedFutureGuardedWorld.world
  (ArithmeticFusedFutureGuardedWorld.Parameters (target s) r e (allowance s)) d I
  (Succ (Add (depth v) p)) (binary StructuralCodes.GExtend X y) (Succ j) (binary StructuralCodes.GExtend Y z)).
Proof.
 pose proof (declaration t A u V p X e y typed computed prefix within shifted) as recovered.
 eapply ArithmeticFusedFutureGuardedWorld.lift;[exact mp|exact world| |field recovered|exact image| |].
 - eapply ArithmeticFusedFutureInsertionBinder.extend;
   [exact mp|field world|field recovered|exact image|field recovered|exact grade|exact annotation].
 - eapply transitive;[exact (physical_depth p within)|apply ArithmeticAdditionCancellation.extend_right].
 - exact (output t u p Zero y (and_left _ _ _ (source_scopes t A typed)) (source_bound t A 2 typed)
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ computed))) within (zero _ _) shifted).
Defined.
End Physical.
End ArithmeticFusedPhysicalPrices.
Print Assumptions ArithmeticFusedPhysicalPrices.physical_depth.
Print Assumptions ArithmeticFusedPhysicalPrices.pair.
Print Assumptions ArithmeticFusedPhysicalPrices.declaration.
Print Assumptions ArithmeticFusedPhysicalPrices.terminal.
