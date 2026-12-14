(** At any retained cutoff a one-declaration map transports the compact
    replacement of both the captured body and its type. Compare the two
    actual worker computations in their already allocated naturality model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticModelCarrier ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations
 ArithmeticWorkerSourceScope ArithmeticHereditaryProgram ArithmeticHereditaryNaturality ArithmeticHereditaryNaturalitySetup
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticOffsetShiftBridge ArithmeticOffsetShiftExtension ArithmeticOffsetSubstitutionSetup ArithmeticShiftFunctionality
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedCapturedMemory
 ArithmeticFusedClosureEnvironment ArithmeticFusedFutureEntry ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticFusedCapturedReturnEdge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation C:=ArithmeticWorkerConstructionSetup.parameters.
Local Abbreviation compact:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation tr:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation raw:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation map_at:=ArithmeticHereditaryNaturalitySetup.mapped.
Local Abbreviation env_nf:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation answer:=ArithmeticFusedCapturedMemory.answer_point.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Section Frame.
Context (G:list formula) (s:setup) (v:frame)
 (started:derives G (start s v))
 (funded:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))).
Let W:=worker s. Let K:=compact W. Let P:=target s.
Let cm:derives G (ArithmeticWorkerConstructionSetup.conditions W):=and_left _ _ _ (and_right _ _ _ funded).
Let hp:=ArithmeticFusedFutureWindow.prefix _ _ _ started.
Let ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ hp.
Let ns:=ArithmeticWorkerConstructionSetup.transport_conditions _ _ cm.
Let chooser:=and_right _ _ _ (and_left _ _ _ started).
Let physical_costs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ chooser)).

Definition scope_output r n E t u (environment:derives G (env_nf K n E))
 (old:derives G (rep K r n E t u)):derives G (scope P n u).
Proof.
 eapply (ArithmeticModelCarrier.original_fact _ (ArithmeticWorkerConstructionSetup.scope_bound W)
  _ (ArithmeticWorkerConstructionSetup.scope_table W));[field physical_costs|
  exact (ArithmeticWorkerConstructionSetup.scope_model _ _ cm)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ ms)|].
 eapply (ArithmeticWorkerSourceScope.replacement _ K _ _ r n E t u);
 [exact (ArithmeticWorkerConstructionSetup.source_conditions _ _ cm)|exact (ArithmeticWorkerConstructionSetup.scope_model _ _ cm)|
  exact (ArithmeticWorkerConstructionSetup.source_scope_include _ _ cm)|exact (ArithmeticWorkerConstructionSetup.source_scope_cover _ _ cm)|
  exact old|exact environment].
Defined.

Definition adjacent r n k E F t u z (cut:derives G (Le k n)) (mapped:derives G (map_at (tr W) k E F))
 (before:derives G (rep K r n E t u)) (after:derives G (rep K r (Succ n) F t z)):
 derives G (raw P k u z).
Proof.
 eapply (ArithmeticModelCarrier.original_fact _ (ArithmeticHereditaryNaturalitySetup.completion_bound (tr W)) _
  (ArithmeticHereditaryNaturalitySetup.completion_table (tr W)));[field physical_costs|
  exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ ns)|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|].
 eapply (ArithmeticHereditaryNaturality.mapped_replace G (tr W) r n E t u k F z);[exact ns|exact cut|exact mapped| |].
 - exact (ArithmeticWorkerConstructionOperations.export_source _ W ArithmeticHereditaryProgram.Replace _ cm before).
 - exact (ArithmeticWorkerConstructionOperations.export_source _ W ArithmeticHereditaryProgram.Replace _ cm after).
Defined.

(** A call at amount a and the next call at the same cutoff determine
    the amount-(a+1) offset of the original output. *)
Definition advance r n k a E F H t u y z
 (cut:derives G (Le k n))
 (room:derives G (Le (Succ a) (ArithmeticOffsetSubstitutionSetup.source_bound (sub P))))
 (environment:derives G (env_nf K n E)) (root:derives G (rep K r n E t u))
 (prior:derives G (off P k a u y)) (mapped:derives G (map_at (tr W) k F H))
 (before:derives G (rep K r (Add n a) F t y)) (after:derives G (rep K r (Add n (Succ a)) H t z)):
 derives G (off P k (Succ a) u z).
Proof.
 eapply (ArithmeticOffsetShiftExtension.advance _ (sub P) n k a u y z);
 [exact ms|exact room|exact cut|exact (scope_output _ _ _ _ _ environment root)|exact prior|].
 eapply (adjacent r (Add n a) k F H t y z);
 [eapply transitive;[exact cut|apply ArithmeticAdditionCancellation.extend_right]|exact mapped|exact before|].
 eapply ArithmeticFactTransport.transport;[|exact after].
 split;[apply eq_reflexivity|split;[apply arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.

Definition unit_value r n k E F t u w z (cut:derives G (Le k n))
 (environment:derives G (env_nf K n E)) (mapped:derives G (map_at (tr W) k E F))
 (old:derives G (rep K r n E t u)) (new:derives G (rep K r (Succ n) F t w))
 (asked:derives G (off P k (Succ Zero) u z)):derives G (Eq w z).
Proof.
 eapply ArithmeticShiftFunctionality.shift_unique;
 [exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact (adjacent _ _ _ _ _ _ _ _ cut mapped old new)|].
 eapply ArithmeticOffsetShiftBridge.one_shift;
 [exact (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ ms)|exact (ArithmeticOffsetSubstitutionSetup.source_model _ _ ms)|
  exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ ms)|exact cut|exact (scope_output _ _ _ _ _ environment old)|exact asked].
Defined.

(** Both calls return the original body and its classifier in the same
    mapped environment.  Use their worker facts for equality, then use the
    second answer's typing at the actual insertion destination. *)
Definition captured O S Q m q clock j C0 n D E F X k t B b r u V x A z U
 (cut:derives G (Le k n)) (mapped:derives G (map_at (tr W) k E F))
 (env:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S Q K m q j C0 n D E))
 (old:derives G (answer O K (interpretation s) S Q m q clock j C0 n D E t B b r u V))
 (new:derives G (answer O K (interpretation s) S Q m q clock j C0 (Succ n) X F t B b r x A))
 (subject:derives G (off P k (Succ Zero) u z)) (classifier:derives G (off P k (Succ Zero) V U)):
 derives G (And (Eq x z) (And (Eq A U) (ty (interpretation s) (Succ n) X z U))).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ old))) as before.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ new))) as after.
 assert (enn:derives G (env_nf K n E)) by (field (and_left _ _ _ (and_right _ _ _ env))).
 pose proof (unit_value Zero n k E F t u x z cut enn mapped (and_left _ _ _ before) (and_left _ _ _ after) subject) as term_eq.
 pose proof (unit_value Zero n k E F B V A U cut enn mapped
   (and_left _ _ _ (and_right _ _ _ before)) (and_left _ _ _ (and_right _ _ _ after)) classifier) as type_eq.
 apply and_intro;[exact term_eq|apply and_intro;[exact type_eq|]].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ after)))].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact term_eq|split;[exact type_eq|exact tt]]]].
Defined.
End Frame.
End ArithmeticFusedCapturedReturnEdge.
Print Assumptions ArithmeticFusedCapturedReturnEdge.advance.
Print Assumptions ArithmeticFusedCapturedReturnEdge.captured.
