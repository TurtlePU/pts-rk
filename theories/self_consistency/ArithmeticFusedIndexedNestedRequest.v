(** Stable physical data for observing one original application across the retained closure witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureWindow ArithmeticFusedResidualResult
 ArithmeticFusedFutureComputedEntry ArithmeticFusedIndexedMemoryResult ArithmeticFusedIndexedNestedTotal ArithmeticFusedCapturedNumerics
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedGradedLookup ArithmeticFusedFramedFunding ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticFusedCapturedPrefix ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlots ArithmeticTypingRowDescent.
Module ArithmeticFusedIndexedNestedRequest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Module I:=ArithmeticFusedIndexedMemoryResult.ArithmeticFusedIndexedMemoryResult.
Module B:=ArithmeticFusedCapturedSlotOriginReturn.ArithmeticFusedCapturedSlotOriginReturn.
Local Abbreviation rn:=rename_term.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier. Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation level:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation joint:=ArithmeticFusedFutureComputedEntry.joined.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Record arguments:=Call {horizon:term; insertion0:term; grade:term; function:term; argument:term; domain0:term; codomain:term;
 annot:term; body:term; value0:term; domtype:term; codtype:term; rank0:term; classifier:term; result0:term; type0:term}.
Definition map (f:term->term) p:=Call (f (horizon p)) (f (insertion0 p)) (f (grade p)) (f (function p)) (f (argument p))
 (f (domain0 p)) (f (codomain p)) (f (annot p)) (f (body p)) (f (value0 p)) (f (domtype p)) (f (codtype p))
 (f (rank0 p)) (f (classifier p)) (f (result0 p)) (f (type0 p)).
Definition next v p:=W.narrow v (horizon p) (insertion0 p).
Definition operand O s v p:=ArithmeticFusedResidualResult.point (local s v) (worlds s v) (seed0 s) (level O (Succ (grade p)))
 (argument p) (domain0 p) (value0 p) (domtype p).
Definition req O s v p:=And (Le (grade p) (ArithmeticFusedCapturedNumerics.carrier s))
 (And (Le (Add (N O) (horizon p)) (remaining v))
 (And (ArithmeticFusedGradedLookup.state (target s) (seed0 s) (level O (grade p)) (depth v)(context v))
 (And (start s (next v p))
 (And (joint (local s v) (function p) (pi (domain0 p) (codomain p)) (lam (annot p) (body p)) (pi (domtype p) (codtype p)))
 (And (operand O s v p)
 (And (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) (rank0 p) (depth v) (context v) (pi (domtype p) (codtype p)))
 (joint (local s (next v p)) (app (function p) (argument p)) (classifier p) (result0 p) (type0 p)))))))).
Definition output O s v p:=I.point O (source s) (tick (next v p)) (local s (next v p))(worlds s (next v p)) (seed0 s) (level O (grade p))
 (app (function p) (argument p)) (classifier p) (result0 p) (type0 p).
Definition capsule O s v p q k CT E t T:=B.point O (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s)
 (source s) (ArithmeticFusedCapturedPrefix.target s v) (worlds s v) (bound s) (tick v) (seed0 s) (level O (Succ (grade p)))
 (depth v) (context v) (lam (annot p) (body p)) (pi (domtype p) (codtype p)) q k CT E t T.
Definition origin0 O s v p:=B.origin O (ArithmeticWorkerConstructionSetup.source (worker s)) (interpretation s)
 (source s)(ArithmeticFusedCapturedPrefix.target s v)(worlds s v)(bound s)(tick v)(seed0 s)(level O (Succ (grade p)))
 (depth v)(context v)(lam (annot p) (body p))(pi (domtype p) (codtype p)).
Lemma req_ren O s v p f:rename_formula f (req O s v p)=req (rename_parameters f O)(move_setup f s)(move_frame f v)(map (rn f) p).
Proof. unfold req,operand,next;cbn [rename_formula];rewrite ArithmeticFusedCapturedNumerics.carrier_ren,ArithmeticFusedGradedLookup.state_ren,
 start_ren,!ArithmeticFusedFutureComputedEntry.joined_ren,ArithmeticFusedResidualResult.point_ren,ArithmeticTypedEnvironmentSyntax.classified_rename,
 !target_ren,!local_ren,interp_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticFusedIndexedNestedTotal.seed_ren,
 !W.narrow_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma output_ren O s v p f:rename_formula f (output O s v p)=output (rename_parameters f O)(move_setup f s)(move_frame f v)(map (rn f) p).
Proof. unfold output,next;rewrite I.point_ren,source_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,W.narrow_ren,
 ArithmeticFusedIndexedNestedTotal.seed_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma capsule_ren O s v p q k CT E t T f:rename_formula f (capsule O s v p q k CT E t T)=capsule (rename_parameters f O)(move_setup f s)(move_frame f v)(map (rn f) p)
 (rn f q)(rn f k)(rn f CT)(rn f E)(rn f t)(rn f T).
Proof. unfold capsule,B.point;cbn [rename_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_ren,ArithmeticFusedCapturedSlots.slots_ren,
 source_ren,ArithmeticFusedCapturedPrefix.target_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,interp_ren,ArithmeticFusedIndexedNestedTotal.seed_ren,
 !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
End ArithmeticFusedIndexedNestedRequest.
