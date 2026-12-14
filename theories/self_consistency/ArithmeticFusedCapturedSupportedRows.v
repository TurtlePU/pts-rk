(** Rebuild support for the actual compact lookup and replacement of a
    captured declaration, sharing one insertion table across the telescope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerSourceScope ArithmeticModelCarrier ArithmeticJointApplicationBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup
 ArithmeticTypingOffsetOrigin ArithmeticFusedFutureWindow ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureGuardedBinder ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedGradedLookup ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure
 ArithmeticFusedGradedPaths ArithmeticFusedResidualObservation ArithmeticFusedCapturedSlotEdge ArithmeticFusedCapturedSlots
 ArithmeticFusedCapturedSlotSupport ArithmeticFusedCapturedReturnEdge ArithmeticFusedEnvironmentWidth
 ArithmeticFusedAtomicAppendBudget ArithmeticPrefixTypingSupport ArithmeticSupportedAtomicInterpretation
 ArithmeticFusedComputedArgument ArithmeticFusedGradedCaptureBody ArithmeticFusedCapturedPrefix ArithmeticFusedMemoryActivation
 ArithmeticSupportedEnvironmentSyntax ArithmeticFusedSpineImages ArithmeticEquality ArithmeticFactTransport
 ArithmeticOffsetShiftBridge ArithmeticOffsetShiftExtension ArithmeticHereditaryNaturalitySetup
 ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount ArithmeticFusedFutureInsertionBinder
 ArithmeticFusedClosureSupportRebase ArithmeticFusedCapturedCompactImage.
Module ArithmeticFusedCapturedSupportedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation Rready:=ArithmeticFusedFutureFamilyContext.ready.
Local Abbreviation W0:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation W1 s v e:=(ArithmeticFusedFutureGuardedWorld.Parameters (target s) (target_depth v) e
 (ArithmeticFusedFutureGuardedWorld.price (W0 s v))).
Local Abbreviation wd:=ArithmeticFusedFutureGuardedPrefixes.window.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation L0 s:=(ArithmeticFusedAtomicAppendBudget.budget (bound s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition identity_frame G s v w Z (ready:Rready G s v w Z):
 derives G (ArithmeticSupportedAtomicInterpretation.frame (ArithmeticFusedCapturedPrefix.target s v)
 (interpretation s) (L0 s) (depth v) (context v) Zero (depth v) (context v)).
Proof.
 pose proof (ArithmeticFusedGradedCaptureBody.initial G s v w Z ready) as initial.
 pose proof (and_left _ _ _ initial) as models.
 pose proof (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started) as started.
 eapply ArithmeticFusedComputedArgument.context_frame.
 - exact (and_left _ _ _ (and_right _ _ _ models)).
 - exact (ArithmeticFusedComputedArgument.append_source _ (local s v) initial (ArithmeticFusedFutureGuardedBinder.worker_room _ s)).
 - exact (ArithmeticFusedCapturedPrefix.target_scope G s v started).
 - exact (ArithmeticFusedMemoryActivation.wellformed G s v started).
Defined.

Definition old_typed G s v w Z (ready:Rready G s v w Z) S0 k C E i A u V
 (bu:derives G (Le u (L0 s))) (bv:derives G (Le V (L0 s)))
 (old:derives G (ArithmeticSupportedEnvironmentSyntax.value S0 (ArithmeticFusedCapturedPrefix.target s v) (K0 s)
 (L0 s) Zero k C (depth v) (context v) Zero (depth v) (context v) E i A u V)):
 derives G (typing (interpretation s) (depth v) (context v) u V).
Proof. eapply ArithmeticSupportedAtomicInterpretation.typed;[exact (identity_frame G s v w Z ready)|exact bu|exact bv|field old]. Defined.

Definition get_scope G s v n F i y (started:derives G (start s v))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (envnf:derives G (nf (K0 s) n F)) (row:derives G (get (K0 s) F i y)):
 derives G (ArithmeticTypingOffsetOrigin.type_scope (target s) n y).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ fund)) as cm.
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ cm) as mk.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ (ArithmeticFusedFutureWindow.prefix _ _ _ started)) as ms.
 pose proof (and_right _ _ _ (and_left _ _ _ started)) as chooser.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ chooser))) as costs.
 eapply (ArithmeticModelCarrier.original_fact _ (ArithmeticWorkerConstructionSetup.scope_bound (worker s))
  _ (ArithmeticWorkerConstructionSetup.scope_table (worker s)));[field costs|
   exact (ArithmeticWorkerConstructionSetup.scope_model _ _ cm)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ ms)|].
 eapply (ArithmeticWorkerSourceScope.from_normal _ (K0 s));[exact mk|exact (ArithmeticWorkerConstructionSetup.scope_model _ _ cm)|
   exact (ArithmeticWorkerConstructionSetup.source_scope_include _ _ cm)|exact (ArithmeticWorkerConstructionSetup.source_scope_cover _ _ cm)|].
 exact (ArithmeticHereditaryNormalOperations.lookup_normal _ (K0 s) F n i y mk envnf row).
Defined.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation tr:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation unit_shift W c u y:=(ArithmeticHereditaryNaturalitySetup.shifted (tr W) c u y).

Section Unit.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:Rready G s v w Z) (n D I c X:term)
 (edge:derives G (ArithmeticFusedFutureGuardedWorld.world (W0 s v) one I n D c X)).
Let started:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started.
Let funded:=ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Funding.
Let P:=target s.
Let cm:=and_left _ _ _ (and_right _ _ _ funded).
Let pre:=ArithmeticFusedFutureWindow.prefix _ _ _ started.
Let ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ pre.
Let costs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ started)))).
Definition unit_offset u y (scope:derives G (ArithmeticTypingOffsetOrigin.type_scope P n u))
 (raw:derives G (unit_shift (worker s) c u y)):derives G (ArithmeticTypingOffsetOrigin.offset P c one u y).
Proof.
 pose proof (and_right _ _ _ edge) as ctx.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _ pre ctx) as fi.
 assert (cut:derives G (Le c n)).
 { eapply (ArithmeticTypingOffsetTransport.cutoff _ (ArithmeticTypingOffsetReamount.at_amount P one I) n D c X);
     [exact fi|field ctx]. }
 eapply (ArithmeticOffsetShiftExtension.advance _ (ArithmeticTypingOffsetParameters.substitutions P) n c Zero u u y).
 - exact ms.
 - eapply transitive;[field ctx|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ pre)].
 - exact cut.
 - exact scope.
 - eapply ArithmeticOffsetShiftBridge.zero_fact;[exact (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ ms)|
    exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ ms)|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ ms)|exact cut|exact scope].
 - eapply (ArithmeticModelCarrier.original_fact _ (ArithmeticHereditaryNaturalitySetup.completion_bound (tr (worker s))) _
      (ArithmeticHereditaryNaturalitySetup.completion_table (tr (worker s))));[field costs|
   exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ (ArithmeticWorkerConstructionSetup.transport_conditions _ _ cm))|
   exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact raw].
Defined.

Context (seed g e J k C E F i A u V y B:term)
 (stored:derives G (ArithmeticFusedCapturedSlots.slots (K0 s) (interpretation s) (W0 s v) seed g n D E))
 (old_nf:derives G (nf (K0 s) n E)) (new_nf:derives G (nf (K0 s) (Succ n) F))
 (old_get:derives G (get (K0 s) E i u)) (old_rep:derives G (replaced (K0 s) Zero n E A V))
 (old_ty:derives G (typing (interpretation s) n D u V))
 (new_get:derives G (get (K0 s) F i y)) (new_rep:derives G (replaced (K0 s) Zero (Succ n) F A B))
 (term_raw:derives G (unit_shift (worker s) c u y)) (type_raw:derives G (unit_shift (worker s) c V B))
 (look:derives G (ArithmeticFusedGradedLookup.state P seed g (Add n one) X))
 (paid:derives G (Le (Add one e) (remaining v))) (table:derives G (ArithmeticTypingOffsetSetup.conditions (wd (W1 s v e) J))).
Let m:=Add n one.
Let depth_eq:=ArithmeticFusedCapturedCompactImage.plus_one G n.
Definition support L:derives G (ArithmeticPrefixTypingSupport.support (wd (W1 s v e) J) L (Succ n) X Zero (Succ n) X y B).
Proof.
 pose proof (unit_offset _ _ (get_scope G s v n E i u started funded old_nf old_get) term_raw) as off_t.
 pose proof (unit_offset _ _ (ArithmeticFusedCapturedReturnEdge.scope_output G s v started funded Zero n E A V old_nf old_rep) type_raw) as off_A.
 pose proof (ArithmeticFusedCapturedSlots.use G _ _ _ seed g n D E i u V stored old_get old_ty) as before.
 pose proof (ArithmeticFusedCapturedSlotEdge.step G P (target_depth v) (remaining v) (ArithmeticFusedFutureGuardedWorld.price (W0 s v))
   seed g n D u V one I c X y B (target_depth v) e before edge look off_t off_A (reflexive G (target_depth v)) paid) as stepped.
 eapply (ArithmeticFusedClosureSupportRebase.depth_equal _ _ _ m (Succ n) X y B depth_eq).
 eapply ArithmeticFusedCapturedSlotSupport.install;[exact table|].
 apply and_intro;[exact (ArithmeticFusedCapturedSlotSupport.ready G s v seed g n D one I c X e started edge look paid)|apply and_intro].
 - apply ArithmeticFusedResidualObservation.at_zero.
   eapply (ArithmeticFusedResidualObservation.observe G (W1 s v e) seed g (ArithmeticFusedInsertionPaths.node Zero m X y B) Zero m X y B);
    [eapply and_right;exact stepped|apply ArithmeticFusedPathClosure.identity].
   eapply ArithmeticFusedCapturedSlotSupport.node_after;[exact edge|exact off_t|exact off_A].
 - apply and_intro;[|apply and_intro;[|apply and_intro]].
   + eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G (K0 s) ArithmeticHereditaryProgram.EnvGet [F;i;y] 2 new_get)|apply ArithmeticFusedFutureGuardedBinder.worker_room].
   + eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G (K0 s) ArithmeticHereditaryProgram.Replace [Zero;Succ n;F;A;B] 4 new_rep)|apply ArithmeticFusedFutureGuardedBinder.worker_room].
   + eapply ArithmeticFactTransport.transport;[|exact (get_scope G s v (Succ n) F i y started funded new_nf new_get)].
     split;[apply ArithmeticEquality.symmetry;exact depth_eq|split;[apply eq_reflexivity|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFusedCapturedReturnEdge.scope_output G s v started funded Zero (Succ n) F A B new_nf new_rep)].
     split;[apply ArithmeticEquality.symmetry;exact depth_eq|split;[apply eq_reflexivity|exact tt]].
Defined.

Definition witness S0 L (images:derives G (ArithmeticFusedSpineImages.images (K0 s) k F))
 (bound_i:derives G (Le (Succ i) k)) (yb:derives G (Le y L)) (bb:derives G (Le B L)):
 derives G (ArithmeticSupportedEnvironmentSyntax.witness S0 (wd (W1 s v e) J) (K0 s)
 L Zero k C (Succ n) X Zero (Succ n) X F i A).
Proof.
 eapply ArithmeticSupportedEnvironmentSyntax.witness_intro;[exact yb|exact bb|].
 apply and_intro;[exact new_get|apply and_intro;[exact new_rep|apply and_intro;[apply support|]]].
 apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedSpineImages.use G _ k F i y images bound_i new_get)|apply here].
Defined.
End Unit.
End ArithmeticFusedCapturedSupportedRows.
Print Assumptions ArithmeticFusedCapturedSupportedRows.old_typed.
Print Assumptions ArithmeticFusedCapturedSupportedRows.get_scope.
Print Assumptions ArithmeticFusedCapturedSupportedRows.witness.
