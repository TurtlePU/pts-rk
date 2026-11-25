(** Collect all five rich results with the worker and shifted environment
    allocated from the original domain. The range is evaluated under that
    same binder in the chosen physical window. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticArgumentPruning
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderExecution
 ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder ArithmeticFusedOuterBinderInputs ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedOuterApplicationBinder ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationChildren.
Module ArithmeticFusedOuterApplicationNamed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection.
Local Abbreviation rn:=rename_term. Local Abbreviation pm:=ArithmeticFusedOuterApplicationChildren.map.
Local Abbreviation worker:=ArithmeticFusedFutureBinderReturn.worker. Local Abbreviation sort:=(unary TSort).
Local Abbreviation child:=ArithmeticFusedFutureBinderExecution.child. Local Abbreviation after:=ArithmeticFusedFutureBinderExecution.after.
Record binder G X u V (q:nat->term) H:=Binder {
 locals:partial G X 4 u V;
 fresh:derives G (conditions (worker (physical X) (current X) q));
 joint:derives G (ArithmeticFusedFutureTypedBinder.joint (physical X) (current X) (assignment X 4) (u 0) q);
 shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true (physical X) (current X) (assignment X 4) (u 0) q H);
 tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve (physical X)));
 storage:derives G (Le H (ArithmeticFusedFutureTypedBinder.next_storage (physical X) (current X)))}.
Arguments locals {G X u V q H} _. Arguments fresh {G X u V q H} _. Arguments joint {G X u V q H} _.
Arguments shift {G X u V q H} _. Arguments tables {G X u V q H} _ _ _. Arguments storage {G X u V q H} _.
Definition keep G J f X u V q H (mv:ArithmeticFusedZeroFrameWitnesses.move G J f) (b:binder G X u V q H):
 binder J (move f X) (pm f u) (pm f V) (pm f q) (rn f H).
Proof.
 constructor;[exact (save _ _ _ _ _ _ _ mv (locals b))| | | | |].
 - pose proof (mv _ (fresh b)) as h;rewrite conditions_rename,ArithmeticFusedFutureTypedBinder.worker_ren in h;exact h.
 - pose proof (mv _ (joint b)) as h;rewrite ArithmeticFusedFutureTypedBinder.joint_ren in h;exact h.
 - pose proof (mv _ (shift b)) as h;rewrite ArithmeticFusedFutureTypedBinder.shifted_ren_for in h;exact h.
 - intros i hi;pose proof (mv _ (tables b i hi)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in h;exact h.
 - pose proof (mv _ (storage b)) as h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureTypedBinder.next_storage_ren in h;exact h.
Defined.
Definition range_point X u q H B VB:=ArithmeticFusedOuterBinderInputs.point (observer X)
 (child (physical X) (current X) q) (after (physical X) (current X) (assignment X 4) (u 0) H)
 (Succ (grade X)) (assignment X 5) (sort (assignment X 11)) B VB.
Record named G X u V q H B VB:=Named {
 chosen:binder G X u V q H; small:derives G (Le B (bound0 X)); small_type:derives G (Le VB (bound0 X));
 range0:derives G (range_point X u q H B VB)}.
Arguments chosen {G X u V q H B VB} _. Arguments small {G X u V q H B VB} _.
Arguments small_type {G X u V q H B VB} _. Arguments range0 {G X u V q H B VB} _.
Definition domain_point G X u V (l:partial G X 4 u V):derives G (point X 0 (u 0) (V 0)).
Proof. exact (and_right _ _ _ (and_right _ _ _ (values l 0 ltac:(lia)))). Defined.
Section Collection.
Variables (goal:request->formula) (ren:forall X f,rename_formula f (goal X)=goal (move f X))
 (complete:forall G X u V q H B VB,named G X u V q H B VB->derives G (goal X)).
Definition under_binder G X u V q H (b:binder G X u V q H):derives G (goal X).
Proof.
 pose (r:=prepared (locals b)).
 pose (query:=ArithmeticFusedOuterApplicationBinder.query _ _ _ _ _ _ _ _ _ _ _ _ _ (scene r) (horizon X) (insertion0 X)
 (Succ (grade X)) (u 0) (V 0) (frame0 r) (domain_point _ _ _ _ (locals b)) q H (span r)
 (fresh b) (joint b) (shift b) (tables b)).
 eapply ArithmeticFusedOuterBinderInputs.open_result;[exact query|].
 intros J f mv B VB bz bv pt. rewrite ren.
 eapply (complete _ _ (pm f u) (pm f V) (pm f q) (rn f H) B VB);constructor.
 - exact (keep _ _ _ _ _ _ _ _ mv b).
 - exact bz.
 - exact bv.
 - change (derives J (ArithmeticFusedOuterBinderInputs.point (rename_parameters f (observer X))
   (ArithmeticFusedFutureFrameEntries.move_setup f (child (physical X) (current X) q))
   (ArithmeticFusedFutureFrameEntries.move_frame f (after (physical X) (current X) (assignment X 4) (u 0) H))
   (Succ (rn f (grade X))) (rn f (assignment X 5)) (rn f (sort (assignment X 11))) B VB)) in pt.
   rewrite ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren,ArithmeticArgumentPruning.unary_rename in pt;exact pt.
Defined.
Definition allocate G X u V (l:partial G X 4 u V):derives G (goal X).
Proof.
 pose (r:=prepared l).
 eapply (ArithmeticFusedFutureTypedBinder.open_step_for true);[exact (ArithmeticFusedOuterApplicationBinder.allocation
 _ _ _ _ _ _ _ _ _ _ _ _ _ (scene r) (horizon X) (insertion0 X) (Succ (grade X)) (u 0) (V 0) (frame0 r) (domain_point _ _ _ _ l))|].
 intros J f mv q H bt bh fr jo sh. rewrite ren.
 eapply (under_binder _ _ (pm f u) (pm f V) q H);constructor.
 - exact (save _ _ _ _ _ _ _ mv l).
 - exact fr.
 - exact jo.
 - exact sh.
 - intros i hi;pose proof (bt i hi) as h;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in h;exact h.
 - rewrite ArithmeticFusedFutureTypedBinder.next_storage_ren in bh;exact bh.
Defined.
Definition all G X (r:ready G X):derives G (goal X).
Proof. exact (select goal ren allocate G X r). Defined.
End Collection.
End ArithmeticFusedOuterApplicationNamed.
Print Assumptions ArithmeticFusedOuterApplicationNamed.all.
