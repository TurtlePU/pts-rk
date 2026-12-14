(** The worker's allocated lift tables cover every compact environment scope,
    including a captured environment produced after the root was chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticShiftEnvelopes ArithmeticSingleEnvironmentBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup ArithmeticOffsetEnvironmentSetup
 ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticFusedCapturedReindexWitness ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations
 ArithmeticFusedZeroSelection ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedReindex ArithmeticFusedCapturedReindexEntries
 ArithmeticClauseFormula ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedMemory ArithmeticFactTransport ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping.
Module ArithmeticFusedCapturedReindexPhysical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module L:=ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Module O:=ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup.
Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module S:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation lift W:=(L.offset_parameters (C.lifts W)).
Local Abbreviation src W:=(C.source W).
Local Abbreviation op:=ArithmeticHereditaryProgram.EnvScope.
Local Abbreviation hfact:=ArithmeticHereditaryFacts.fact.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in field z].

Definition compact_scope G W n k E (h:derives G (C.conditions W))
 (sc:derives G (hfact (N.worker_table (src W)) (Succ (N.worker_bound (src W))) op [n;k;E])):
 derives G (ArithmeticOffsetEnvironmentSyntax.source_scoped (lift W) n k E).
Proof.
 assert (base:derives G (Le (N.syntax_bound (src W)) (L.base_bound (C.lifts W)))).
 { eapply transitive;[exact (C.source_scope_include _ _ h)|].
   eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (C.root_shift_cover _ _ h)]. }
 assert (work:derives G (Le (N.worker_bound (src W)) (L.source_bound (C.lifts W)))).
 { eapply transitive;[do 2 apply ArithmeticCallBounds.forget_successor;exact (C.lift_depth_cover _ _ h)|].
   eapply transitive;[apply ArithmeticSingleEnvironmentBounds.source_capacity|exact (C.root_construction_cover _ _ h)]. }
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ op [n;k;E] work base
   (N.original_model _ _ (C.source_conditions _ _ h)) (ArithmeticWorkerConstructionOperations.root_original_model _ _ h)
   (N.worker_model _ _ (C.source_conditions _ _ h)) (ArithmeticWorkerConstructionOperations.root_source_model _ _ h) sc).
Defined.

Definition transported_scope G W n k F (h:derives G (C.conditions W))
 (sc:derives G (ArithmeticOffsetEnvironmentSyntax.scoped (lift W) n k F)):
 derives G (hfact (T.worker_table (C.transport W)) (Succ (T.worker_bound (C.transport W))) op [n;k;F]).
Proof.
 pose proof (C.lift_conditions _ _ h) as l.
 pose proof (L.offset_conditions _ _ l) as m.
 pose proof (C.transport_conditions _ _ h) as tt0.
 eapply (ArithmeticHereditaryCarrier.two_model_fact _ _ _ _ _ _ _ _ _ op [n;k;F]);[|exact (C.lift_syntax_cover _ _ h)| |exact (T.original_model _ _ tt0)|exact (O.target_model _ _ m)|exact (T.worker_model _ _ tt0)|exact sc].
 - eapply transitive;[exact (L.worker_cover _ _ l)|exact (C.lift_worker_cover _ _ h)].
 - exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ (O.coherence _ _ m)).
Defined.

Definition duration G s (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (S.maps s) (S.worker s) (S.width s) (S.duration s))):
 derives G (Le (S.duration s) (N.worker_bound (src (S.worker s)))).
Proof.
 pose (w:=S.width s);pose (h:=S.duration s);pose (m:=ArithmeticFusedFutureMapChoice.visible w h).
 eapply transitive with (t:=Add w h);[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive with (t:=m);[unfold m,ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick|].
 eapply transitive with (t:=ArithmeticFusedFutureCompactChoice.get m);[exact (ArithmeticCallBounds.call_field _ _ [m;m;m] 0)|].
 field (and_right _ _ _ (and_right _ _ _ fund)).
Defined.

Definition physical G s n k E c d (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (S.maps s) (S.worker s) (S.width s) (S.duration s)))
 (paid:derives G (Le d (S.duration s))) (cut:derives G (Le c n))
 (sc:derives G (hfact (N.worker_table (src (S.worker s))) (Succ (N.worker_bound (src (S.worker s)))) op [n;k;E])):
 derives G (ArithmeticFusedCapturedReindex.certificate (lift (S.worker s)) c d n k E).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ fund)) as h.
 eapply ArithmeticFusedCapturedReindex.map_total;[exact (L.offset_conditions _ _ (C.lift_conditions _ _ h))| |exact cut|exact (compact_scope _ _ _ _ _ h sc)].
 eapply transitive;[exact paid|].
 eapply transitive;[exact (duration _ _ fund)|do 2 apply ArithmeticCallBounds.forget_successor;exact (C.lift_depth_cover _ _ h)].
Defined.
(** The same image at amount one also satisfies the map relation used by
    hereditary naturality, in the already selected transport worker. *)
Definition map_room G W (h:derives G (C.conditions W)):derives G
 (ArithmeticFusedCapturedReindexWitness.room (lift W) (T.base (C.transport W))).
Proof.
 apply and_intro;[exact (T.map_conditions _ _ (C.transport_conditions _ _ h))|].
 apply and_intro;[exact (C.root_worker_cover _ _ h)|apply and_intro].
 - eapply transitive;[exact (L.worker_cover _ _ (C.lift_conditions _ _ h))|exact (C.lift_worker_cover _ _ h)].
 - eapply transitive;[exact (C.lift_syntax_cover _ _ h)|exact (ArithmeticWorkerConstructionOperations.completion_include _ _ h)].
Defined.
Definition unit G W n k E c (h:derives G (C.conditions W)) (cut:derives G (Le c n))
 (sc:derives G (hfact (N.worker_table (src W)) (Succ (N.worker_bound (src W))) op [n;k;E])):
 derives G (ArithmeticFusedCapturedReindex.unit_certificate (lift W) (T.base (C.transport W)) c n k E).
Proof.
 eapply ArithmeticFusedCapturedReindex.unit_map;[apply and_intro;[exact (L.offset_conditions _ _ (C.lift_conditions _ _ h))|exact (map_room _ _ h)]|
 |exact cut|exact (compact_scope _ _ _ _ _ h sc)].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply ArithmeticCallBounds.forget_successor;exact (C.lift_depth_cover _ _ h).
Defined.
Definition image W c n k E F:=And (ArithmeticFusedCapturedReindexEntries.mapped (lift W) c (Succ Zero) E F)
 (And (T.mapped (C.transport W) c E F)
 (hfact (T.worker_table (C.transport W)) (Succ (T.worker_bound (C.transport W))) op [Succ n;k;F])).
Definition limit W E:=Exp (ArithmeticOffsetEnvironmentSyntax.exponent (lift W) E).
Definition result W c n k E:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (limit W E)
 (image (C.up_parameters 1 W) (ArithmeticClauseFormula.up 1 c) (ArithmeticClauseFormula.up 1 n)
 (ArithmeticClauseFormula.up 1 k) (ArithmeticClauseFormula.up 1 E) (Var 0)).
Definition unit_image G W n k E c (h:derives G (C.conditions W)) (cut:derives G (Le c n))
 (sc:derives G (hfact (N.worker_table (src W)) (Succ (N.worker_bound (src W))) op [n;k;E])):
 derives G (result W c n k E).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 1 (limit W E) G _ h) as hh.
 unfold ArithmeticQuantifierBlocks.raise in hh;rewrite C.conditions_rename in hh.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 1 (limit W E));[|exact (unit G W n k E c h cut sc)].
 match goal with |-derives (?p0::?J) _=>pose proof (here J p0) as pair end.
 apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ pair)))|apply and_intro].
 - eapply imp_elim;[exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ pair)))|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|eapply (transported_scope _ (C.up_parameters 1 W));[apply under;exact hh|exact (and_right _ _ _ (and_right _ _ _ pair))]].
   split;[|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero].
Defined.
Definition captured G s O0 P Q m tick n D t V q k C0 E t0 B c d
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (S.maps s) (S.worker s) (S.width s) (S.duration s)))
 (paid:derives G (Le d (S.duration s))) (cut:derives G (Le c n))
 (origin:derives G (ArithmeticFusedCapturedMemory.origin_point O0 (src (S.worker s)) P Q m tick n D t V q k C0 E t0 B)):
 derives G (ArithmeticFusedCapturedReindex.certificate (lift (S.worker s)) c d n k E).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin))) as env.
 eapply physical;[exact fund|exact paid|exact cut|].
 exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ env)))).
Defined.
End ArithmeticFusedCapturedReindexPhysical.
Print Assumptions ArithmeticFusedCapturedReindexPhysical.physical.
Print Assumptions ArithmeticFusedCapturedReindexPhysical.transported_scope.
Print Assumptions ArithmeticFusedCapturedReindexPhysical.unit.
Print Assumptions ArithmeticFusedCapturedReindexPhysical.unit_image.
Print Assumptions ArithmeticFusedCapturedReindexPhysical.captured.
