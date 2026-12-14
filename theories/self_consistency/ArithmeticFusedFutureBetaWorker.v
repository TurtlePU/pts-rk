(** Execute the real lower-rank worker on a generated lambda body in the
    complete supported environment assembled from the computed sibling. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroScopedInitialFrame ArithmeticFusedWorkerRow ArithmeticFusedFutureWorker.
Module ArithmeticFusedFutureBetaWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation base:=ArithmeticFusedFutureWorldEnvironment.Parameters.
Local Abbreviation compact:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation eta P:=(ArithmeticFusedFutureWorldEnvironment.construction P).
Local Abbreviation high P:=(ArithmeticFusedFutureWorldEnvironment.target P).
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation ext:=(binary GExtend).
Definition locals a k C A (i:nat):=match i with 4=>Succ k|5=>ext C A|_=>a i end.
Definition image_root a P:=base (eta P) (ArithmeticFusedFutureWorldEnvironment.maps P) (target_offset a) (ArithmeticFusedFutureWorldEnvironment.source P) (high P)
 (ArithmeticFusedFutureWorldEnvironment.ceiling P) (ArithmeticFusedFutureWorldEnvironment.width P) (ArithmeticFusedFutureWorldEnvironment.arity P) (ArithmeticFusedFutureWorldEnvironment.domain P)
 (a 6) (a 7) (ArithmeticFusedFutureWorldEnvironment.env P).
Definition with_compact W w R V J I:=ArithmeticWorkerConstructionSetup.WorkerConstructionParameters (compact w R V J I) (ArithmeticWorkerConstructionSetup.transport W) (ArithmeticWorkerConstructionSetup.lifts W)
 (ArithmeticWorkerConstructionSetup.scope_bound W) (ArithmeticWorkerConstructionSetup.scope_table W) (ArithmeticWorkerConstructionSetup.destination_bound W) (ArithmeticWorkerConstructionSetup.destination_table W)
 (ArithmeticWorkerConstructionSetup.root_worker W) (ArithmeticWorkerConstructionSetup.root_identity W).
(** Consume the actual captured environment after append. This entry point
    uses only destination scope and output well-formedness. *)
Definition supported_scoped G O S (a:nat->term) w R N J I L E body B
 (M:ready G (layout O S a)) (H:supplied_scoped G O S a)
 (MK:derives G (ArithmeticTypedModelSyntax.point w R N J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start w (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit w) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) w))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L w))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (destination (layout O S a)) (a 6) (a 7)))
 (EG:derives G (ArithmeticSupportedEnvironmentSyntax.environment O (source_offset a) (target_offset a)
  (compact w R N J I) L Zero (a 4) (a 5) (a 6) (a 7) Zero (a 4) (a 5) (a 6) (a 7) E))
 (storage:forall x,In x [R;N;J;I]->derives G (Le x (box (layout O S a))))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O (a 4) (a 5) body B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (a 4) body)):
 derives G (result (layout O S a) (a 4) (a 5) body B (a 6) (a 7) E).
Proof.
 exact (ArithmeticFusedZeroScopedInitialFrame.total G O S a M H w R N J I L E body B
 MK LG BC RES BK BN BE BL WF EG storage TY NF).
Defined.
Section Generated.
Variables (G:list formula) (O S N:parameters) (a:nat->term) (P:ArithmeticFusedFutureWorldEnvironment.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (k C A E t T u V m w R N0 J I body B:term) (S0:ArithmeticTypingOffsetParameters.parameters).
Let b:=locals a k C A.
Let F:=layout O S b.
Let P0:=image_root b P.
Let W0:=with_compact W w R N0 J I.
Definition run (M:ready G F) (H:supplied G O S b)
 (MI:derives G (ArithmeticFusedFutureWorldEnvironment.initial P0)) (U:derives G (ArithmeticFusedFutureComputedEntry.joined P0 t T u V))
 (Y:derives G (ArithmeticFusedFutureZeroImage.prior O W0 N (high P0) m k C (a 6) (a 7) E A u V)) (C0:derives G (ArithmeticFusedFutureZeroImage.crossing P0 W0))
 (JV:derives G (ArithmeticFusedFutureZeroImage.shared (target_offset b) (high P0))) (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified (high P0) Zero (a 6) (a 7) V))
 (OLD:derives G (old O S0 (target_offset b) (compact w R N0 J I) m k C (a 6) (a 7) E))
 (MK:derives G (ArithmeticTypedModelSyntax.point w R N0 J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start w (ext C A) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit w) (a 0))) (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) w))
 (BK:derives G (Le (Succ k) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le (ext E u) (a 3))) (BL:derives G (Le m w))
 (storage:forall x,In x [R;N0;J;I]->derives G (Le x (box F)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C A) body B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) body)):
 derives G (result F (Succ k) (ext C A) body B (a 6) (a 7) (ext E u)).
Proof.
 pose proof (ArithmeticFusedFutureZeroAppend.computed G P0 O W0 N S0 (source_offset b) m k C E A t T u V MI U Y C0 JV CL OLD) as Z.
 exact (ArithmeticFusedFutureWorker.total G O S b M H w R N0 J I m (ext E u) body B MK LG BC RES BK BN BE BL Z storage TY NF).
Defined.
End Generated.
End ArithmeticFusedFutureBetaWorker.
Print Assumptions ArithmeticFusedFutureBetaWorker.run.
Print Assumptions ArithmeticFusedFutureBetaWorker.supported_scoped.
