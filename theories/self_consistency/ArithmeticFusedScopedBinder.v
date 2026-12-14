(** Lift a recovered physical insertion at any cutoff. Low declaration
    scope and all child lookups are derived in the existing observers. The
    annotation's typing remains the strict recursive source premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin
 ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticFusedFutureEntry
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionBinder ArithmeticFusedPhysicalBinder
 ArithmeticFusedLookupRecovery ArithmeticFusedBinderLookup ArithmeticFusedScopedPaths
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureAnchor ArithmeticFusedPhysicalPrices.
Module ArithmeticFusedScopedBinder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation nf P n A:=(fact (Q.src_aux P) (Succ (Q.src_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation ctx P n D:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition declaration G P data n D d I k X A V size (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (world:derives G (W.world P d I n D k X))
 (parent:derives G (ArithmeticFusedLookupRecovery.input (W.core P) data (Add n d) X))
 (normal:derives G (nf (W.core P) n A)) (shifted:derives G (off (W.core P) k d A V))
 (head:derives G (Le (invoke Scope [Add n d;V]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (W.core P))))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (W.core P))))
 (value_data:derives G (Le V data)):
 derives G (ArithmeticFusedLookupRecovery.result (W.core P) (Succ (Add n d)) (ext X V)).
Proof.
 pose (q:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ _ _ _ _ _ _ _ m (and_right _ _ _ world)) as mq.
 pose proof (ArithmeticTypingOffsetTransport.cutoff _ q n D k X mq ltac:(field (and_right _ _ _ world))) as cutoff.
 pose proof (ArithmeticFusedPhysicalBinder.recover _ (W.core P) n k d A V size m cutoff
   ltac:(field (and_right _ _ _ world)) normal shifted head scope_room normal_room) as nv.
 exact (ArithmeticFusedBinderLookup.extension _ (W.core P) data (Add n d) X V m parent
   (ArithmeticTypingOffsetCarrier.normal_subject _ (W.core P) _ _ m nv) value_data).
Defined.
Definition lift G P data n D d I k X A V size g i t B u C
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (world:derives G (W.world P d I n D k X))
 (parent:derives G (ArithmeticFusedLookupRecovery.input (W.core P) data (Add n d) X))
 (source:derives G (ctx (W.core P) (Succ n) (ext D A)))
 (normal:derives G (nf (W.core P) n A)) (shifted:derives G (off (W.core P) k d A V))
 (head:derives G (Le (invoke Scope [Add n d;V]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (W.core P))))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (W.core P))))
 (value_data:derives G (Le V data))
 (depth:derives G (Le n (W.price P))) (annotation:derives G (Le A (W.price P)))
 (grade:derives G (fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) Natural [g;i]))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P))
   (Add n d) X V (unary StructuralCodes.TSort g)))
 (subject:derives G (off (W.core P) (Succ k) d t u))
 (classifier:derives G (off (W.core P) (Succ k) d B C)):
 derives G (ArithmeticFusedScopedPaths.possible P (Succ n) (ext D A) t B d I (Succ k) (ext X V) u C).
Proof.
 apply and_intro;[apply and_intro;[|apply and_intro;assumption]|].
 - eapply W.lift;[exact m|exact world| |exact source|exact shifted|exact depth|exact annotation].
   eapply ArithmeticFusedFutureInsertionBinder.extend;
   [exact m|field world|exact source|exact shifted|exact normal|exact grade|exact typed].
 - pose proof (declaration _ _ _ _ _ _ _ _ _ _ _ _ m world parent normal shifted head scope_room normal_room value_data) as r.
   apply and_intro;[|field r].
   eapply ArithmeticFactTransport.transport;[|eapply and_left;exact r].
   split;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition from_frame G s v w Z (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z) t A u V p X e y
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureFrameEntries.classifier s)
   (ArithmeticFusedFutureFrameEntries.arity v) (ArithmeticFusedFutureFrameEntries.domain v) t A))
 (computed:derives G (ArithmeticFusedFutureComputedEntry.joined (ArithmeticFusedFutureFrameEntries.local s v) t A u V))
 (prefix:derives G (ArithmeticFusedFutureAnchor.start (ArithmeticFusedFutureFrameEntries.target s)
   (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v) p X e
   (ArithmeticFusedPhysicalPrices.prefix_bound s)))
 (within:derives G (Le p (ArithmeticFusedFutureFrameEntries.remaining v)))
 (shifted:derives G (off (ArithmeticFusedFutureFrameEntries.target s) Zero p u y)):
 derives G (ArithmeticFusedLookupRecovery.result (ArithmeticFusedFutureFrameEntries.target s)
   (Succ (Add (ArithmeticFusedFutureFrameEntries.depth v) p)) (ext X y)).
Proof.
 pose proof (and_left _ _ _ prefix) as m.
 pose proof (ArithmeticFusedPhysicalPrices.declaration G s v w Z ready t A u V p X e y
   typed computed prefix within shifted) as low.
 eapply ArithmeticFusedBinderLookup.extension;[exact m| | |].
 - apply and_intro;[field (and_left _ _ _ (and_right _ _ _ prefix))|apply and_intro;field prefix].
 - exact (ArithmeticTypingOffsetCarrier.normal_subject _ _ _ _ m (and_left _ _ _ low)).
 - eapply transitive;[|exact (ArithmeticFusedPhysicalPrices.allowance_prefix G s v w Z ready)].
   eapply (ArithmeticFusedPhysicalPrices.output G s v w Z ready t u p Zero y);
   [exact (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready t A typed))
   |exact (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready t A 2 typed)
   |exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ computed)))|exact within|apply zero|exact shifted].
Defined.
End ArithmeticFusedScopedBinder.
Print Assumptions ArithmeticFusedScopedBinder.declaration.
Print Assumptions ArithmeticFusedScopedBinder.lift.
Print Assumptions ArithmeticFusedScopedBinder.from_frame.
