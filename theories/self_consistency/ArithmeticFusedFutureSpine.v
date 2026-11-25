(** Continue an actual rank-one beta spine in the original source body below
    its retained lambda, keeping the precise numerical grades of its product. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorker ArithmeticFusedFutureBetaWorker ArithmeticFusedReturnedClassifier ArithmeticFusedBinderAssembly ArithmeticJointStructuralCases ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedReturnedOrigin ArithmeticFusedReturnedSpine.
Module ArithmeticFusedFutureSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation base:=ArithmeticFusedFutureWorldEnvironment.Parameters.
Local Abbreviation compact:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation eta P:=(ArithmeticFusedFutureWorldEnvironment.construction P).
Local Abbreviation high P:=(ArithmeticFusedFutureWorldEnvironment.target P).
Local Abbreviation old O S Q K m k C n D E:=(ArithmeticSupportedEnvironmentSyntax.entries O S Q K m Zero k C n D Zero k C n D E).
Local Abbreviation ext:=(binary GExtend).
Import ArithmeticFusedFutureBetaWorker.ArithmeticFusedFutureBetaWorker.
Section Generated.
Variables (G:list formula) (O S N:parameters) (a:nat->term) (P:ArithmeticFusedFutureWorldEnvironment.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (k C A E t T u V m w R N0 J I body B:term) (S0:ArithmeticTypingOffsetParameters.parameters).
Let b:=locals a k C A.
Let F:=layout O S b.
Let P0:=image_root b P.
Let W0:=with_compact W w R N0 J I.
Theorem continue c j ann v X Y0 (M:ready G F) (H:supplied G O S b)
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
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) body))
 (TC:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C A) B (unary TSort c)))
 (NC:derives G (ArithmeticFusedBinderAssembly.grade O c j))
 (RT:derives G (ArithmeticTypedEnvironmentSyntax.replaced (terminal F) Zero (a 6) (ext E u) body (binary TLam ann v)))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (terminal F) Zero (a 6) (ext E u) B (binary TPi X Y0))):
 derives G (ArithmeticFusedReturnedOrigin.origin O (destination F) (Succ k) (ext C A) (a 6) (a 7) body B j X Y0).
Proof.
 pose proof (ArithmeticFusedFutureZeroAppend.computed G P0 O W0 N S0 (source_offset b) m k C E A t T u V MI U Y C0 JV CL OLD) as Z.
 pose proof (ArithmeticFusedFutureWorker.initialize G O S b M H w R N0 J I m (ext E u) MK LG BC RES BK BN BE BL Z) as st.
 pose (v0:=ArithmeticFusedZeroInitialFrame.fields (compact w R N0 J I) (ext C A) m (a 6)(a 7)(ext E u)).
 assert (frame:ArithmeticFusedReturnedOrigin.frame G O S b v0 (Succ k)(ext C A)).
 { constructor;[exact M|exact H| |exact st].
   apply (ArithmeticFusedZeroInitialFrame.bounded_fields G O S b H v0 (Succ k)(ext C A) st).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In ArithmeticFusedZeroInitialFrame.fields v0];auto. }
 exact (ArithmeticFusedReturnedSpine.follow G O S b v0 (Succ k)(ext C A) body B c j ann v X Y0 frame TY NF TC NC RT RV).
Qed.
End Generated.
End ArithmeticFusedFutureSpine.
Print Assumptions ArithmeticFusedFutureSpine.continue.
