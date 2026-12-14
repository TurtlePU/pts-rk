(** Execute the two rank-zero substitutions in the generated environment and
    recover the precise product grades of a returned functional value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticNumericEnvelopes ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureZeroAppend
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroInitialFrame ArithmeticFusedFutureWorker ArithmeticFusedFutureBetaWorker ArithmeticFusedReturnedClassifier ArithmeticFusedBinderAssembly ArithmeticJointStructuralCases ArithmeticWorkerBodyParallelResetGrade.
Module ArithmeticFusedFutureReturned.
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
Theorem returned c j ann v V0 (M:ready G F) (H:supplied G O S b)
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
 (NB:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ k) B))
 (NC:derives G (ArithmeticFusedBinderAssembly.grade O c j))
 (RT:derives G (ArithmeticTypedEnvironmentSyntax.replaced (terminal F) Zero (a 6) (ext E u) body (binary TLam ann v)))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (terminal F) Zero (a 6) (ext E u) B V0)):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed (destination F) (a 6) (a 7) ann v V0 j).
Proof.
 pose proof (ArithmeticFusedFutureZeroAppend.computed G P0 O W0 N S0 (source_offset b) m k C E A t T u V MI U Y C0 JV CL OLD) as Z.
 pose (work:=fun t1 A1=>ArithmeticFusedFutureWorker.total G O S b M H w R N0 J I m (ext E u) t1 A1 MK LG BC RES BK BN BE BL Z storage).
 eapply (ArithmeticFusedReturnedClassifier.returned G (classes F) (terminal F) (destination F) (width F) Zero (Succ k) (ext C A) (a 6) (a 7) (ext E u) body B c j ann v V0);
 [exact (M terminal_model)|exact (M destination_model)|exact (work _ _ TY NF)|exact (work _ _ TC NB)|exact RT|exact RV|].
 eapply (ArithmeticJointStructuralCases.original_fact _ O (destination F));[exact (M origin_model)|exact (M destination_model)| |exact NC].
 eapply transitive;[exact (M source_syntax)|exact (M terminal_syntax)].
Qed.
End Generated.
End ArithmeticFusedFutureReturned.
Print Assumptions ArithmeticFusedFutureReturned.returned.
