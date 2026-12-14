(** Transport one older declared slot on its actual two compact child rows.
    The old worker types are only used to recover scopes. No typing judgment
    or replacement-existence theorem for the new environment is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticHereditaryNormalOperations ArithmeticJointEnvironment
 ArithmeticTypedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticEnvironmentLookupViews ArithmeticEnvironmentMapSeed
 ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations
 ArithmeticFusedCapturedReindexRow ArithmeticFusedIndexedLiftReplacement ArithmeticFusedIndexedLiftOffset ArithmeticFusedIndexedSlots
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureGuardedWorld ArithmeticFusedGradedLookup ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters ArithmeticFusedCapturedSlotEdge ArithmeticFusedCapturedCompactImage
 ArithmeticFusedResidualVariable.
Module ArithmeticFusedIndexedLiftInherited.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module U:=ArithmeticWorkerConstructionOperations.ArithmeticWorkerConstructionOperations.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation tr:=C.transport. Local Abbreviation K:=C.source. Local Abbreviation P:=W.Parameters.
Local Abbreviation one:=(Succ Zero). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope. Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation up2:=(fun i:nat=>2+i).
Local Abbreviation es W0 E F:=(ArithmeticCheckerFacts.fact (worker_table (K W0)) (Succ (worker_bound (K W0)))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;F]).
Local Abbreviation raw O a b:=(ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) Shift [Zero;a;b]).
Definition chosen G W0 q root h price e seed g k n D E I dst Y i a s u V y B
 (cm:derives G (C.conditions W0)) (qm:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (sc:derives G (scoped (K W0) n k E)) (normal:derives G (nf (K W0) n E)) (map:derives G (es W0 E Y))
 (hold:derives G (X.result (P q root h price) seed g n D u V))
 (edge:derives G (W.world (P q root h price) one I n D Zero dst))
 (look:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)) (paid:derives G (Le (Add one e) h))
 (su:derives G (scope q n u)) (sv:derives G (scope q n V)) (decl:derives G (T.shifted (tr W0) Zero a s))
 (old_y:derives G (get (K W0) E i u)) (old_b:derives G (replaced (K W0) Zero n E a V))
 (new_y:derives G (get (K W0) (lift Y) (Succ i) y)) (new_b:derives G (replaced (K W0) Zero (Succ n) (lift Y) s B)):
 derives G (X.result (P q root e price) seed g (Succ n) dst y B).
Proof.
 pose proof (C.transport_conditions _ _ cm) as models.
 pose proof (ArithmeticEnvironmentMapSeed.from_shift G (T.base (tr W0)) E Y (T.map_conditions _ _ models)
  (U.export_source G W0 ArithmeticHereditaryProgram.EnvShift [E;Y] cm map)) as mapped.
 pose proof (ArithmeticEnvironmentLookupViews.successor_view _ _ _ _ _ _ _ _ _ _ (worker_model _ _ (C.source_conditions _ _ cm)) new_y) as tail.
 pose proof (ArithmeticFusedCapturedReindexRow.lookup_shift G W0 Zero E Y i u y cm mapped old_y tail) as uy.
 pose proof (ArithmeticFusedIndexedLiftReplacement.fusion G W0 Zero n k E Y a s V B cm sc normal map old_b decl new_b) as vb.
 pose proof (ArithmeticFusedIndexedLiftOffset.unit G (P q root h price) _ _ n D I Zero dst u y qm
 (T.completion_model _ _ models) (ArithmeticOrderDeductions.zero _ _) su edge uy) as subject.
 pose proof (ArithmeticFusedIndexedLiftOffset.unit G (P q root h price) _ _ n D I Zero dst V B qm
 (T.completion_model _ _ models) (ArithmeticOrderDeductions.zero _ _) sv edge vb) as class.
 pose proof (ArithmeticFusedCapturedSlotEdge.step G q root h price seed g n D u V one I Zero dst y B root e
  hold edge look subject class (reflexive _ _) paid) as obs.
 eapply (ArithmeticFusedResidualVariable.move_root _ _ _ _ (Add n one) dst y B);
 [apply ArithmeticFusedCapturedCompactImage.plus_one|apply eq_reflexivity|apply eq_reflexivity|exact (and_right _ _ _ obs)].
Defined.
Definition successor G O S0 W0 N L q root h price e seed g k C0 n D E I dst Y i a s y B
 (cm:derives G (C.conditions W0)) (qm:derives G (ArithmeticTypingOffsetSetup.conditions q)) (mo:derives G (conditions O))
 (small:derives G (Le (syntax_bound O) (T.completion_bound (tr W0))))
 (scope_of:forall H f,move G H f->forall t,derives H (ArithmeticHereditaryNormalSyntax.normal (rename_parameters f (K W0)) (rn f n) t)->
  derives H (scope (Q.rename_parameters f q) (rn f n) t))
 (sc:derives G (scoped (K W0) n k E)) (normal:derives G (nf (K W0) n E))
 (found:derives G (J.witness S0 (K W0) N L Zero k C0 n D E i a))
 (slots:derives G (X.slots O (K W0) (P q root h price) seed g k C0 n D E)) (map:derives G (es W0 E Y))
 (edge:derives G (W.world (P q root h price) one I n D Zero dst))
 (look:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)) (paid:derives G (Le (Add one e) h))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C0 i a)) (decl:derives G (raw O a s))
 (new_y:derives G (get (K W0) (lift Y) (Succ i) y)) (new_b:derives G (replaced (K W0) Zero (Succ n) (lift Y) s B)):
 derives G (X.result (P q root e price) seed g (Succ n) dst y B).
Proof.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Shift [Zero;a;s] small (original_model _ _ mo)
   (T.completion_model _ _ (C.transport_conditions _ _ cm)) decl) as shifted.
 eapply (eliminate 2 L);[|exact found];unfold raise;rewrite X.result_ren.
 match goal with |-derives ?M _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 L G _ : move G M up2) end.
 pose proof (mv _ cm) as mm;rewrite C.conditions_rename in mm.
 pose proof (mv _ qm) as qq;rewrite ArithmeticTypingOffsetSetup.conditions_rename in qq.
 pose proof (mv _ sc) as sc2;rewrite scoped_rename in sc2.
 pose proof (mv _ normal) as ne;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in ne.
 pose proof (mv _ slots) as ss;rewrite X.slots_ren in ss.
 pose proof (mv _ lk) as ll;rewrite lookup_rename in ll.
 pose proof (mv _ map) as ff;rewrite ArithmeticCheckerFacts.fact_rename in ff;cbn [List.map] in ff.
 pose proof (mv _ edge) as we;rewrite W.world_ren in we.
 pose proof (mv _ look) as lg;rewrite ArithmeticFusedGradedLookup.state_ren in lg.
 pose proof (mv _ shifted) as dz;rewrite ArithmeticCheckerFacts.fact_rename in dz;cbn [List.map] in dz.
 pose proof (mv _ new_y) as yy;rewrite get_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in yy.
 pose proof (mv _ new_b) as bb;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in bb.
 match goal with |-derives (?a0::?base) _=>pose proof (here base a0) as row end.
 pose proof (and_left _ _ _ row) as gu;pose proof (and_left _ _ _ (and_right _ _ _ row)) as cv.
 pose proof (C.source_conditions _ _ mm) as mk.
 eapply (chosen _ (C.up_parameters 2 W0) (Q.up_parameters 2 q) _ _ _ _ _ _ (up 2 k) (up 2 n) _ (up 2 E)
  (up 2 I) _ (up 2 Y) (up 2 i) (up 2 a) (up 2 s) (Var 1) (Var 0));
 [exact mm|exact qq|exact sc2|exact ne|exact ff| |exact we|exact lg|exact (mv _ paid)| | |exact dz|exact gu|exact cv|exact yy|exact bb].
 - eapply X.use;[exact ss|exact (mv _ bi)|exact ll|exact gu|exact cv].
 - apply (scope_of _ up2 mv);eapply ArithmeticHereditaryNormalOperations.lookup_normal;[exact mk|exact ne|exact gu].
 - apply (scope_of _ up2 mv);eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact cv|exact ne].
Defined.
End ArithmeticFusedIndexedLiftInherited.
Print Assumptions ArithmeticFusedIndexedLiftInherited.successor.
