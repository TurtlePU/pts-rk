(** A returned variable can be observed through every retained insertion using
    its readout typing and the context's recovered lookups. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticNaturalModelRecovery ArithmeticOffsetShiftEnvelopes ArithmeticOffsetSubstitutionSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureWindow
 ArithmeticFusedFutureLeaves ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedLookupRecovery ArithmeticFusedGradedLookup ArithmeticFusedPhysicalVariable
 ArithmeticFusedScopedVariable ArithmeticFusedScopedVariablePaths ArithmeticFusedGradedPaths
 ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths ArithmeticFusedCapturedMemory
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticNaturalHeadRecovery
 ArithmeticTypedModelSyntax ArithmeticDigitBounds ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice
 ArithmeticFusedZeroSelection ArithmeticTypingOffsetLeaves ArithmeticFusedGradedLeaves ArithmeticFusedResidualVariable
 ArithmeticWorkerConstructionSetup ArithmeticJointApplicationBounds ArithmeticHereditaryProgram.
Module ArithmeticFusedCapturedLeafPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation Q := ArithmeticTypingOffsetParameters.parameters.
Local Abbreviation var := (unary StructuralCodes.TVar).
Local Abbreviation sort := (unary StructuralCodes.TSort).
Local Abbreviation K s := (ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation wb s := (ArithmeticHereditaryNormalSetup.worker_bound (K s)).
Local Abbreviation worlds := ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation node := ArithmeticFusedInsertionPaths.node.
Local Abbreviation rn := rename_term.
Local Abbreviation raw P op xs := (fact (ArithmeticTypingOffsetParameters.out_original P)
  (Succ (ArithmeticTypingOffsetParameters.out_bound P)) op xs).
Local Ltac field h := first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Definition index_witness G (P:Q) n D a i A (m:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (ctx:derives G (ArithmeticFusedLookupRecovery.result P n D))
 (nf:derives G (raw P Natural [a;i])) (lk:derives G (raw P Lookup [D;i;A]))
 (below:derives G (Le (Succ i) n)):
 derives G (ArithmeticFusedPhysicalVariable.witness P n D (var a) A a i).
Proof.
 apply and_intro;[apply eq_reflexivity|apply and_intro].
 - eapply ArithmeticNaturalModelRecovery.recover;[exact (ArithmeticTypingOffsetModels.target_original _ _ m)|
     exact (ArithmeticTypingOffsetOperations.offset_original _ _ m)| |exact nf].
   eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.numeric_limit|
     exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact below|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [n;D] 0 (and_left _ _ _ ctx))|].
   eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_input_bound _ _ m)|apply ArithmeticAdditionCancellation.extend_right].
 - apply and_intro;[exact (ArithmeticFusedLookupRecovery.use _ _ _ _ _ (and_right _ _ _ ctx) lk)|exact below].
Defined.

Definition variable G s v seed g n D a A (started:derives G (start s v))
 (ctx:derives G (ArithmeticFusedLookupRecovery.result (target s) n D))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (interpretation s) n D (var a) A)):
 derives G (ArithmeticFusedResidualObservation.validity (worlds s v) seed g (node Zero n D (var a) A)).
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix _ _ _ started) as prefix.
 apply ArithmeticFusedResidualObservation.restrict,ArithmeticFusedGradedPaths.restrict,ArithmeticFusedScopedVariablePaths.valid;
   [exact prefix|].
 eapply (ArithmeticFusedFutureLeaves.read G true (interpretation s) n D a A);
   [exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ started)|exact typed|].
 intros K f move i nf facts.
 rewrite ArithmeticFusedScopedVariable.value_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticArgumentPruning.unary_rename.
 rewrite interp_ren in nf,facts.
 pose proof (move _ prefix) as mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename,target_ren in mp.
 pose proof (move _ ctx) as mc;rewrite ArithmeticFusedLookupRecovery.result_ren,target_ren in mc.
 eapply (ArithmeticFusedScopedVariable.pack _ _ _ _ _ _ (rn f a) i),index_witness;
   [exact mp|exact mc|exact nf|exact (and_left _ _ _ facts)|exact (and_right _ _ _ facts)].
Defined.

Definition returned_variable G s v seed g O K PS QS m q tick k C E t B b r a A
 (started:derives G (start s v)) (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (actual:derives G (ArithmeticFusedCapturedMemory.answer_point O K (interpretation s) PS QS m q tick k C
   (depth v) (context v) E t B b r (var a) A)):
 derives G (ArithmeticFusedResidualObservation.validity (worlds s v) seed g (node Zero (depth v) (context v) (var a) A)).
Proof.
 eapply variable;[exact started|exact (and_right _ _ _ current)|].
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ actual))) as point.
 field point.
Defined.
(** The same worker that returned the literal bounds its sort code. Its
    numeral query fits the source table used by the existing sort-path theorem. *)
Definition grade_room G s :
 derives G (Le (invoke Natural [wb s;wb s]) (ArithmeticTypingOffsetParameters.src_bound (target s))).
Proof.
 pose (h:=ArithmeticFusedFutureObserverChoice.hi (worker s) (bound s) (price s)).
 assert (bh:derives G (Le (wb s) h)) by (unfold h,ArithmeticFusedFutureObserverChoice.hi;ArithmeticFusedZeroSelection.pick).
 change (derives G (Le (invoke Natural [wb s;wb s]) (ArithmeticFusedFutureObserverChoice.input_at (origin s)
   (worker s) (width s) (bound s) (price s) (duration s)
   (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s))))).
 unfold ArithmeticFusedFutureObserverChoice.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive with (t:=ArithmeticTypedModelSyntax.syntax_limit h);
   [|unfold h,ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick].
 unfold ArithmeticTypedModelSyntax.syntax_limit;eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;cbn;lia|].
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - eapply transitive;[exact bh|]. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply successor_right,reflexive].
 - apply ArithmeticStructuralCallBounds.pair_monotone;[exact bh|apply reflexive].
Defined.

Definition sort_at G s v seed g n D a A (started:derives G (start s v))
 (small:derives G (Le a (wb s)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (interpretation s) n D (sort a) A)):
 derives G (ArithmeticFusedResidualObservation.validity (worlds s v) seed g (node Zero n D (sort a) A)).
Proof.
 eapply (ArithmeticFusedFutureLeaves.read G false (interpretation s) n D a A);
   [exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ started)|exact typed|].
 intros J f move i nf eq.
 rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
   ArithmeticFusedInsertionPaths.node_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (move _ started) as st;rewrite start_ren in st.
 pose proof (ArithmeticFusedFutureWindow.prefix _ _ _ st) as mp.
 pose proof (move _ typed) as dt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,interp_ren,ArithmeticArgumentPruning.unary_rename in dt.
 rewrite interp_ren in nf. cbn [ArithmeticFusedFutureLeaves.data] in eq.
 eapply ArithmeticFusedResidualVariable.move_root;[apply eq_reflexivity|apply eq_reflexivity|exact eq|].
 apply ArithmeticFusedResidualObservation.restrict.
 eapply (ArithmeticFusedGradedLeaves.sort_valid _ _ _ _ _ i);[exact mp| |].
 - eapply ArithmeticNaturalHeadRecovery.bounded;[exact (ArithmeticTypingOffsetModels.target_original _ _ mp)|
     exact (ArithmeticTypingOffsetSetup.source_original _ _ mp)|exact (grade_room _ (move_setup f s))|exact nf|exact (move _ small)].
 - eapply ArithmeticTypingOffsetLeaves.values_transport;[apply eq_reflexivity|exact eq|exact dt].
Defined.

Definition returned_sort G s v seed g O PS QS m q tick k C E t B b r a A (started:derives G (start s v))
 (actual:derives G (ArithmeticFusedCapturedMemory.answer_point O (K s) (interpretation s) PS QS m q tick k C
   (depth v) (context v) E t B b r (sort a) A)):
 derives G (ArithmeticFusedResidualObservation.validity (worlds s v) seed g (node Zero (depth v) (context v) (sort a) A)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ actual))) as point.
 eapply sort_at;[exact started| |field point].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
 exact (ArithmeticJointApplicationBounds.worker_field G (K s) ArithmeticHereditaryProgram.Replace
   [Zero;depth v;E;t;sort a] 4 (and_left _ _ _ point)).
Defined.
End ArithmeticFusedCapturedLeafPaths.
Print Assumptions ArithmeticFusedCapturedLeafPaths.variable.
Print Assumptions ArithmeticFusedCapturedLeafPaths.returned_variable.
Print Assumptions ArithmeticFusedCapturedLeafPaths.returned_sort.
