(** Extend the source context and put variable zero on the mapped environment.
    An inherited declaration is read in both original contexts. At their
    common destination, high typing uniqueness identifies the two classifiers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticLookupViews ArithmeticEnvironmentLookupViews ArithmeticEnvironmentLookupFunctionality
 ArithmeticJointEnvironment ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticFusedFutureGuardedWorld ArithmeticFusedLookupRecovery ArithmeticLiftedEnvironmentSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedCapturedSlots ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsOrigin
 ArithmeticFusedIndexedLiftVariable ArithmeticFusedResidualVariable.
Module ArithmeticFusedIndexedLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module I:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation up2:=(fun i:nat=>2+i).
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition parent G O K N (P:W.parameters) seed g k C n D F Lt i A y B
 (mk:derives G (conditions K)) (mn:derives G (conditions N))
 (env:derives G (J.environment O K N Lt Zero k C n D F)) (ss:derives G (I.slots O K P seed g k C n D F))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C i A)) (gy:derives G (get K F i y))
 (ty:derives G (typing N n D y B)):derives G (I.result P seed g n D y B).
Proof.
 pose proof (J.use G O K N Lt Zero k C n D F i A env bi lk) as found.
 eapply (eliminate 2 Lt);[|exact found];unfold raise;rewrite I.result_ren.
 match goal with |-derives ?M _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 Lt G _ : move G M up2) end.
 pose proof (mv _ mk) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ mn) as nn;rewrite conditions_rename in nn.
 pose proof (mv _ ss) as s0;rewrite I.slots_ren in s0.
 pose proof (mv _ lk) as ll;rewrite lookup_rename in ll.
 pose proof (mv _ gy) as gg;rewrite get_rename in gg.
 pose proof (mv _ ty) as tt0;rewrite typing_rename in tt0.
 match goal with |-derives (?a::?ctx) _=>pose proof (here ctx a) as chosen end.
 pose proof (and_left _ _ _ chosen) as gu;pose proof (and_left _ _ _ (and_right _ _ _ chosen)) as cv.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen))) as ht.
 eapply (ArithmeticFusedCapturedSlots.chosen _ (up_parameters 2 N) (W.up0 2 P) (up 2 seed) (up 2 g)
  (up 2 n) (up 2 D) (Var 1) (Var 0));
 [exact nn|exact (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ _ _ _ _ _ _ _ _ (worker_model _ _ mm) gu gg)|
 exact ht|eapply I.use;[exact s0|exact (mv _ bi)|exact ll|exact gu|exact cv]|exact tt0].
Defined.
Definition inherited G O K N P seed g k C n D F Lt i A y B
 (mk:derives G (conditions K)) (mn:derives G (conditions N))
 (env:derives G (J.environment O K N Lt Zero k C n D F)) (ss:derives G (I.slots O K P seed g k C n D F))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C i A)) (gy:derives G (get K (lift F) (Succ i) y))
 (ty:derives G (typing N n D y B)):derives G (I.result P seed g n D y B).
Proof. eapply parent;[exact mk|exact mn|exact env|exact ss|exact bi|exact lk| |exact ty].
 exact (ArithmeticEnvironmentLookupViews.successor_view _ _ _ _ _ _ _ _ _ _ (worker_model _ _ mk) gy). Defined.
Definition zero G K N (P:W.parameters) seed g n D F i y B
 (size:syntax_bound N=Q.out_bound (W.core P)) (table:syntax_table N=Q.out_original (W.core P))
 (mp:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P))) (mk:derives G (conditions K)) (mn:derives G (conditions N))
 (ctx:derives G (ArithmeticFusedLookupRecovery.result (W.core P) n D)) (ez:derives G (Eq i Zero))
 (gy:derives G (get K (lift F) i y)) (ty:derives G (typing N n D y B)):derives G (I.result P seed g n D y B).
Proof.
 assert (at0:derives G (get K (lift F) Zero y)).
 { eapply ArithmeticFactTransport.transport;[|exact gy];repeat first[split|exact ez|apply eq_reflexivity|exact tt]. }
 pose proof (ArithmeticEnvironmentLookupViews.zero_value _ _ _ _ _ _ _ _ _ (worker_model _ _ mk) at0) as same.
 assert (vt:derives G (typing N n D fresh B)).
 { eapply ArithmeticFactTransport.transport;[|exact ty];repeat first[split|exact same|apply eq_reflexivity|exact tt]. }
 eapply (ArithmeticFusedResidualVariable.move_root _ P seed g n D fresh B);[apply eq_reflexivity|apply symmetry;exact same|apply eq_reflexivity|].
 exact (ArithmeticFusedIndexedLiftVariable.variable G P N seed g n D Zero B size table mp mn ctx vt).
Defined.
Definition at_index G O K N (P:W.parameters) seed g k C decl n D F Lt i y B A
 (size:syntax_bound N=Q.out_bound (W.core P)) (table:syntax_table N=Q.out_original (W.core P))
 (mo:derives G (conditions O)) (mk:derives G (conditions K)) (mn:derives G (conditions N))
 (mp:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P))) (ctx:derives G (ArithmeticFusedLookupRecovery.result (W.core P) n D))
 (env:derives G (J.environment O K N Lt Zero k C n D F)) (ss:derives G (I.slots O K P seed g k C n D F))
 (bi:derives G (Le (Succ i) (Succ k))) (lk:derives G (lookup O (ext C decl) i A))
 (gy:derives G (get K (lift F) i y)) (ty:derives G (typing N n D y B)):derives G (I.result P seed g n D y B).
Proof.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view _ _ _ C decl i A (original_model _ _ mo) lk)| |].
 - eapply (zero _ K N P seed g n D F i);[exact size|exact table|apply under;exact mp|apply under;exact mk|
   apply under;exact mn|apply under;exact ctx|eapply and_left;apply here|apply under;exact gy|apply under;exact ty].
 - eapply (eliminate 2 (syntax_bound O));[|apply here];unfold raise;rewrite I.result_ren.
   match goal with |-derives ?M _=>assert (mv:move G M up2) by
   (intros X h;apply under;apply push,under;exact h) end.
   pose proof (mv _ mk) as mm;rewrite conditions_rename in mm.
   pose proof (mv _ mn) as nn;rewrite conditions_rename in nn.
   pose proof (mv _ env) as en;rewrite J.environment_rename in en.
   pose proof (mv _ ss) as s0;rewrite I.slots_ren in s0.
   pose proof (mv _ gy) as gg;rewrite get_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename in gg.
   pose proof (mv _ ty) as tt0;rewrite typing_rename in tt0.
   match goal with |-derives (?a::?base) _=>pose proof (here base a) as entry end.
   pose proof (and_left _ _ _ entry) as ei;pose proof (and_left _ _ _ (and_right _ _ _ entry)) as old.
   eapply (inherited _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 N) (W.up0 2 P) _ _
     (up 2 k) (up 2 C) _ _ (up 2 F) (up 2 Lt) (Var 0) (Var 1));[exact mm|exact nn|exact en|exact s0| |exact old| |exact tt0].
   + apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply ArithmeticEquality.successor;exact ei|exact (mv _ bi)].
   + eapply ArithmeticFactTransport.transport;[|exact gg];repeat first[split|exact ei|apply eq_reflexivity|exact tt].
Defined.
Definition lifted G O K N (P:W.parameters) seed g k C decl n D F Lt Lc
 (size:syntax_bound N=Q.out_bound (W.core P)) (table:syntax_table N=Q.out_original (W.core P))
 (mo:derives G (conditions O)) (mk:derives G (conditions K)) (mn:derives G (conditions N))
 (mp:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P))) (ctx:derives G (ArithmeticFusedLookupRecovery.result (W.core P) n D))
 (tail:derives G (J.environment O K N Lt Zero k C n D F)) (ss:derives G (I.slots O K P seed g k C n D F))
 (child:derives G (J.environment O K N Lc Zero (Succ k) (ext C decl) n D (lift F))):
 derives G (I.slots O K P seed g (Succ k) (ext C decl) n D (lift F)).
Proof.
 apply I.introduce;intros M f mv i A y B bi lk gy cb.
 pose proof (mv _ mo) as om;rewrite conditions_rename in om.
 pose proof (mv _ mk) as km;rewrite conditions_rename in km.
 pose proof (mv _ mn) as nm;rewrite conditions_rename in nm.
 pose proof (mv _ mp) as pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pm.
 pose proof (mv _ ctx) as cc;rewrite ArithmeticFusedLookupRecovery.result_ren in cc.
 pose proof (mv _ tail) as en;rewrite J.environment_rename in en.
 pose proof (mv _ ss) as s0;rewrite I.slots_ren in s0.
 pose proof (mv _ child) as ch;rewrite J.environment_rename in ch.
 pose proof (ArithmeticFusedIndexedSlotsOrigin.typed M _ _ _ _ _ _ _ _ _ i A y B km ch bi lk gy cb) as ty.
 rewrite ArithmeticBinaryConstructors.binary_rename in lk;rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename in gy.
 eapply at_index;[| |exact om|exact km|exact nm|exact pm|exact cc|exact en|exact s0|exact bi|exact lk|exact gy|exact ty].
 - change (rn f (syntax_bound N)=rn f (Q.out_bound (W.core P)));rewrite size;reflexivity.
 - change (rn f (syntax_table N)=rn f (Q.out_original (W.core P)));rewrite table;reflexivity.
Defined.
End ArithmeticFusedIndexedLift.
Print Assumptions ArithmeticFusedIndexedLift.inherited.
Print Assumptions ArithmeticFusedIndexedLift.lifted.
