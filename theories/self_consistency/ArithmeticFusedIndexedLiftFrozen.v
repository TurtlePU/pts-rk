(** All source declarations in a genuine binder extension. The old and new
    frames may interpret lambda declarations in a third observer. Only the
    old get and classifier rows, and the fresh variable's typing, are used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticLookupViews ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticEnvironmentMapSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedFormationFrozen ArithmeticFusedIndexedLiftInherited
 ArithmeticFusedIndexedLift ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsOrigin ArithmeticFusedFramedNormal ArithmeticFusedGradedLookup
 ArithmeticFusedLookupRecovery ArithmeticFusedCapturedCompactImage ArithmeticFusedFutureGuardedWorld ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.
Module ArithmeticFusedIndexedLiftFrozen.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedIndexedFormationFrozen.ArithmeticFusedIndexedFormationFrozen.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Local Abbreviation K:=C.source. Local Abbreviation P:=W.Parameters. Local Abbreviation rn:=rename_term.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation es H E Y:=(ArithmeticCheckerFacts.fact (worker_table H) (Succ (worker_bound H))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;Y]).
Local Abbreviation up2:=(fun i:nat=>2+i).
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cover H q:=(And (Le (syntax_bound H) (Q.src_bound q)) (Le (normal_bound H) (Q.src_bound q))).
Definition graded_context G q seed g n dst (h:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)):
 derives G (ArithmeticFusedLookupRecovery.result q (Succ n) dst).
Proof.
 pose proof (and_right _ _ _ h) as lo;apply and_intro;[|exact (and_right _ _ _ lo)].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ lo)].
 repeat first[split|apply ArithmeticFusedCapturedCompactImage.plus_one|apply eq_reflexivity|exact tt].
Defined.
Section Row.
Context (G:list formula) (O S0:parameters) (W0:C.parameters) (N:parameters) (q:Q.parameters)
 (root h price e seed g k C0 decl n D E I dst Y:term).
Context (size:syntax_bound N=Q.out_bound q) (table:syntax_table N=Q.out_original q)
 (cm:derives G (C.conditions W0)) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (mo:derives G (conditions O)) (mn:derives G (conditions N))
 (base:derives G (Le (syntax_bound O) (syntax_bound (K W0)))) (room:derives G (cover (K W0) q))
 (old:derives G (R.environment O S0 (K W0) N k C0 n D E))
 (new:derives G (R.environment O S0 (K W0) N (Succ k) (ext C0 decl) (Succ n) dst (lift Y)))
 (slots:derives G (X.slots O (K W0) (P q root h price) seed g k C0 n D E))
 (map0:derives G (es (K W0) E Y)) (edge:derives G (W.world (P q root h price) one I n D Zero dst))
 (look:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)) (paid:derives G (Le (Add one e) h)).
Definition at_index i A y B (bi:derives G (Le (Succ i) (Succ k))) (lk:derives G (lookup O (ext C0 decl) i A))
 (gy:derives G (get (K W0) (lift Y) i y)) (cb:derives G (replaced (K W0) Zero (Succ n) (lift Y) A B)):
 derives G (X.result (P q root e price) seed g (Succ n) dst y B).
Proof.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view _ _ _ C0 decl i A (original_model _ _ mo) lk)| |].
 - eapply (ArithmeticFusedIndexedLift.zero _ (K W0) N (P q root e price) seed g (Succ n) dst Y i);
   [exact size|exact table|apply under;exact mq|apply under;exact (C.source_conditions _ _ cm)|apply under;exact mn|
    apply under;exact (graded_context G q seed g n dst look)|eapply and_left;apply here|apply under;exact gy|].
   apply under;eapply ArithmeticFusedIndexedSlotsOrigin.typed_witness;[exact (C.source_conditions _ _ cm)|
    exact (R.use G O S0 (K W0) N (Succ k) (ext C0 decl) (Succ n) dst (lift Y) i A new bi lk)|exact gy|exact cb].
 - eapply (eliminate 2 (syntax_bound O));[|apply here];unfold raise;rewrite X.result_ren.
   match goal with |-derives ?M _=>assert (mv:move G M up2) by (intros a ha;apply under;apply push,under;exact ha) end.
   pose proof (mv _ cm) as mm;rewrite C.conditions_rename in mm.
   pose proof (mv _ mo) as om;rewrite conditions_rename in om.
   pose proof (mv _ mq) as qm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in qm.
   pose proof (mv _ old) as en;rewrite R.environment_ren in en.
   pose proof (mv _ slots) as s2;rewrite X.slots_ren in s2.
   pose proof (mv _ map0) as ff;rewrite ArithmeticCheckerFacts.fact_rename in ff;cbn [List.map] in ff.
   pose proof (mv _ edge) as we;rewrite W.world_ren in we.
   pose proof (mv _ look) as lg;rewrite ArithmeticFusedGradedLookup.state_ren in lg.
   pose proof (mv _ gy) as yy;rewrite get_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in yy.
   pose proof (mv _ cb) as bb;rewrite replaced_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in bb.
   match goal with |-derives (?a::?d) _=>pose proof (here d a) as row end.
   pose proof (and_left _ _ _ row) as ei;pose proof (and_left _ _ _ (and_right _ _ _ row)) as lk0.
   match goal with |-derives ?H _=>assert (ix:derives H (Le (Succ (Var 0)) (up 2 k))) end.
   { apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply ArithmeticEquality.successor;exact ei|exact (mv _ bi)]. }
   pose (ww:=C.up_parameters 2 W0);pose (qq:=Q.up_parameters 2 q).
   eapply (ArithmeticFusedIndexedLiftInherited.successor _ (up_parameters 2 O) (up_parameters 2 S0) ww (up_parameters 2 N)
    (worker_bound (K ww)) qq _ _ _ _ _ _ (up 2 k) (up 2 C0) (up 2 n) _ (up 2 E) (up 2 I) _ (up 2 Y) (Var 0) (Var 1) (up 2 A));
   [exact mm|exact qm|exact om| | |exact (and_left _ _ _ en)|exact (and_left _ _ _ (and_right _ _ _ en))|
    exact (R.use _ _ _ _ _ _ _ _ _ _ (Var 0) (Var 1) en ix lk0)|exact s2|exact ff|exact we|exact lg|exact (mv _ paid)|
    exact ix|exact lk0|exact (and_right _ _ _ (and_right _ _ _ row))| |exact bb].
   + eapply transitive;[exact (mv _ base)|]. eapply transitive;[exact (C.source_syntax_include _ ww mm)|].
     exact (ArithmeticEnvironmentMapSetup.syntax_capacity _ _ (T.map_conditions _ _ (C.transport_conditions _ _ mm))).
   + intros H f act t norm;pose proof (act _ mm) as wm;rewrite C.conditions_rename in wm.
     pose proof (act _ qm) as mqf;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mqf.
     eapply (ArithmeticFusedFramedNormal.relative_scope H (rename_parameters f (K ww)) (Q.rename_parameters f qq));[exact (act _ (mv _ room))|exact (C.source_conditions _ _ wm)|exact mqf|exact norm].
   + eapply ArithmeticFactTransport.transport;[|exact yy];repeat first[split|exact ei|apply eq_reflexivity|exact tt].
Defined.
End Row.
Section Whole.
Context (G:list formula) (O S0:parameters) (W0:C.parameters) (N:parameters) (q:Q.parameters)
 (root h price e seed g k C0 decl n D E I dst Y:term).
Context (size:syntax_bound N=Q.out_bound q) (table:syntax_table N=Q.out_original q)
 (cm:derives G (C.conditions W0)) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (mo:derives G (conditions O)) (mn:derives G (conditions N))
 (base:derives G (Le (syntax_bound O) (syntax_bound (K W0)))) (room:derives G (cover (K W0) q))
 (old:derives G (R.environment O S0 (K W0) N k C0 n D E))
 (new:derives G (R.environment O S0 (K W0) N (Succ k) (ext C0 decl) (Succ n) dst (lift Y)))
 (slots:derives G (X.slots O (K W0) (P q root h price) seed g k C0 n D E))
 (map0:derives G (es (K W0) E Y)) (edge:derives G (W.world (P q root h price) one I n D Zero dst))
 (look:derives G (ArithmeticFusedGradedLookup.state q seed g (Add n one) dst)) (paid:derives G (Le (Add one e) h)).
Definition all:derives G (X.slots O (K W0) (P q root e price) seed g (Succ k) (ext C0 decl) (Succ n) dst (lift Y)).
Proof.
 apply X.introduce;intros H f mv i A y B bi lk gy cb.
 pose proof (mv _ cm) as mm;rewrite C.conditions_rename in mm.
 pose proof (mv _ mq) as qm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in qm.
 pose proof (mv _ mo) as om;rewrite conditions_rename in om.
 pose proof (mv _ mn) as nm;rewrite conditions_rename in nm.
 pose proof (mv _ old) as en;rewrite R.environment_ren in en.
 pose proof (mv _ new) as ch;rewrite R.environment_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in ch.
 pose proof (mv _ slots) as ss;rewrite X.slots_ren in ss.
 pose proof (mv _ map0) as ff;rewrite ArithmeticCheckerFacts.fact_rename in ff.
 pose proof (mv _ edge) as we;rewrite W.world_ren in we.
 pose proof (mv _ look) as lg;rewrite ArithmeticFusedGradedLookup.state_ren in lg.
 rewrite ArithmeticBinaryConstructors.binary_rename in lk;rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename in gy,cb.
 eapply (at_index H (rename_parameters f O) (rename_parameters f S0) (C.rename_parameters f W0) (rename_parameters f N)
  (Q.rename_parameters f q) _ _ _ _ _ _ (rn f k) (rn f C0) (rn f decl) (rn f n) _ (rn f E) (rn f I) _ (rn f Y));
 [| |exact mm|exact qm|exact om|exact nm|exact (mv _ base)|exact (mv _ room)|exact en|exact ch|exact ss|exact ff|
 exact we|exact lg|exact (mv _ paid)|exact bi|exact lk|exact gy|exact cb].
 - change (rn f (syntax_bound N)=rn f (Q.out_bound q));rewrite size;reflexivity.
 - change (rn f (syntax_table N)=rn f (Q.out_original q));rewrite table;reflexivity.
Defined.
End Whole.
End ArithmeticFusedIndexedLiftFrozen.
Print Assumptions ArithmeticFusedIndexedLiftFrozen.all.
