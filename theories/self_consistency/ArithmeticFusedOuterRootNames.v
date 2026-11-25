(** Parameters shared by the two observations at the root of a singleton
    substitution. Their renaming laws allow the insertion table to be chosen
    after the checker, the worker, and the source observer. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypedSingleSetup ArithmeticTypingShiftSetup
 ArithmeticTypingOffsetParameters ArithmeticFusedZeroInitialFrame ArithmeticFusedSingleFields ArithmeticNumericEnvelopes
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderActions ArithmeticFusedFutureCommonObserver
 ArithmeticFusedFutureSourceObserver ArithmeticFusedFutureFrameEntries ArithmeticFusedFuturePhysicalRoot
 ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedMemoryHorizon ArithmeticFusedOuterChoice ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterRootNames.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation src:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation ext:=(binary GExtend).
Definition horizon H e:=ArithmeticFusedMemoryHorizon.horizon (src H) (dst H) e.
Definition prefix H e R N q:=ArithmeticFusedFutureSourceObserver.prefix
 (ArithmeticFusedFutureBinderChoice.source (src H)) (horizon H e) R N q.
Definition observer H e R N q U I:=ArithmeticFusedFutureCommonObserver.observer (prefix H e R N q) Zero U I.
Definition basis H n E e R N q U I:=ArithmeticFusedFuturePhysicalRoot.basis (src H) (dst H) (dst H)
 (observer H e R N q U I) (Succ n) n E.
Definition physical_root H n D A E e W maps a R N q U I:=
 let h:=horizon H e in let w:=basis H n E e R N q U I in let width:=ArithmeticFusedFutureLiftedBudget.width w h in
 let m:=ArithmeticFusedFutureMapChoice.visible width h in
 Setup (src H) (ArithmeticWorkerConstructionSetup.source W) W maps a R N U I q (ext D A) D width m
 (ArithmeticFusedFuturePhysicalAssembly.credit_limit m) h.
Definition frame0 H n A u E s:=ArithmeticFusedFuturePhysicalRoot.frame s (Succ n) n E
 (ArithmeticFusedSingleFields.limit (ArithmeticTypingShiftSetup.context_bound (ArithmeticTypedSingleSetup.source_transport H)) n A u).
Lemma horizon_ren H e f:rn f (horizon H e)=horizon (single f H) (rn f e).
Proof. unfold horizon,ArithmeticFusedMemoryHorizon.horizon;cbn [rename_term];rewrite ArithmeticFusedFutureBinderChoice.source_ren;reflexivity. Qed.
Lemma prefix_ren H e R N q f:ArithmeticTypingOffsetParameters.rename_parameters f (prefix H e R N q)=
 prefix (single f H) (rn f e) (rn f R) (rn f N) (fun i=>rn f (q i)).
Proof. unfold prefix;rewrite ArithmeticFusedFutureSourceObserver.prefix_ren,ArithmeticFusedFutureBinderChoice.source_ren,horizon_ren;reflexivity. Qed.
Lemma observer_ren H e R N q U I f:rename_parameters f (observer H e R N q U I)=
 observer (single f H) (rn f e) (rn f R) (rn f N) (fun i=>rn f (q i)) (rn f U) (rn f I).
Proof. unfold observer;rewrite ArithmeticFusedFutureCommonObserver.obs_ren,prefix_ren;reflexivity. Qed.
Lemma basis_ren H n E e R N q U I f:rn f (basis H n E e R N q U I)=
 basis (single f H) (rn f n) (rn f E) (rn f e) (rn f R) (rn f N) (fun i=>rn f (q i)) (rn f U) (rn f I).
Proof. unfold basis;rewrite ArithmeticFusedOuterChoice.basis_ren,observer_ren;reflexivity. Qed.
Lemma physical_root_ren H n D A E e W maps a R N q U I f:move_setup f (physical_root H n D A E e W maps a R N q U I)=
 physical_root (single f H) (rn f n) (rn f D) (rn f A) (rn f E) (rn f e) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f maps) (ArithmeticFusedFutureBinderActions.tables f a)
 (rn f R) (rn f N) (fun i=>rn f (q i)) (rn f U) (rn f I).
Proof.
 unfold physical_root,move_setup;cbn [origin physical worker ArithmeticFusedFutureFrameEntries.maps tables src_graph src_normal src_worker src_entries src_maps
 original_ctx original_target width bound price duration].
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedFutureGuardedCompletion.credit_ren,
 ArithmeticFusedFutureMapChoice.visible_ren,ArithmeticFusedFutureLiftedBudget.width_ren,basis_ren,horizon_ren;reflexivity.
Qed.
Lemma frame0_ren H n A u E s f:move_frame f (frame0 H n A u E s)=
 frame0 (single f H) (rn f n) (rn f A) (rn f u) (rn f E) (move_setup f s).
Proof.
 unfold frame0,ArithmeticFusedFuturePhysicalRoot.frame,move_frame.
 cbn [tick cost clock source_depth target_depth passed arity domain depth context env remaining insertion storage].
 rewrite ArithmeticFusedSingleFields.limit_rename.
 unfold ArithmeticFusedZeroInitialFrame.log_start,ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent.
 change (rn f (ArithmeticTypingOffsetParameters.insert_table (target s))) with
  (ArithmeticTypingOffsetParameters.insert_table (ArithmeticTypingOffsetParameters.rename_parameters f (target s))).
 rewrite target_ren;reflexivity.
Qed.
End ArithmeticFusedOuterRootNames.
