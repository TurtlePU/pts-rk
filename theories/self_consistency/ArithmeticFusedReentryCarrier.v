(** Reserve zero-rank typing re-entry before constructing the target prefix.
    The original worker and the numerical horizon/data reserve are inputs;
    no target table or target carrier occurs on the right-hand side. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticHereditaryNaturalitySetup ArithmeticTypedModelSyntax
 ArithmeticJointWorkerHelpers ArithmeticJointWorkerReserve ArithmeticTermTowerBounds ArithmeticSupportedLiftActions
 ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroVariable
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroBinderRoom ArithmeticFusedZeroApplicationRoom
 ArithmeticFusedZeroApplicationClosure ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation
 ArithmeticSupportedEnvironmentFrame ArithmeticFusedFutureSourceReserve ArithmeticGuardedPriceActions
 ArithmeticParallelPassBudget.
Module ArithmeticFusedReentryCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Definition base O W:=sum [ArithmeticFusedFutureSourceReserve.bound O;syntax_bound (src W);
 normal_bound (src W);entry_bound (src W);
 ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport W)].
Definition numerics O W h D I:=sum
 [ArithmeticJointWorkerHelpers.reserve (base O W)
   (ArithmeticTermTowerBounds.iterate ArithmeticJointWorkerHelpers.height D) h;D;h;I].
Definition terminal x:=sum [Add x x;ArithmeticScopeCarrier.scope_limit (Add x x);
 ArithmeticNormalCallBounds.both_head (Add x x) (Add x x);
 ArithmeticFusedZeroBinderRoom.worker x;ArithmeticFusedZeroApplicationRoom.worker x].
Definition model x:=ArithmeticTypedModelSyntax.instance (terminal x) Zero Zero Zero Zero.
Definition target x:=sum [ArithmeticTypedModelSyntax.syntax_limit (terminal x);
 ArithmeticTypedModelSyntax.normal_limit (terminal x);
 ArithmeticFusedZeroBinderRoom.normal x x;ArithmeticFusedZeroApplicationRoom.normal (Add x x);
 ArithmeticFusedZeroApplicationClosure.capacity (model x);
 ArithmeticPolynomialWorkerScope.capacity x;ArithmeticFusedDomainQuotation.capacity x;
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [x;x];
 ArithmeticSupportedEnvironmentFrame.typing_limit x x x].
Lemma base_ren O W f:rename_term f (base O W)=base (rename_parameters f O)
 (ArithmeticWorkerConstructionSetup.rename_parameters f W).
Proof. unfold base,sum;cbn [fold_right rename_term];
 rewrite ArithmeticFusedFutureSourceReserve.bound_ren;reflexivity. Qed.
Lemma numerics_ren O W h D I f:rename_term f (numerics O W h D I)=numerics
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (rename_term f h) (rename_term f D) (rename_term f I).
Proof. unfold numerics,sum,ArithmeticJointWorkerHelpers.reserve;cbn [fold_right rename_term];
 rewrite base_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma terminal_ren x f:rename_term f (terminal x)=terminal (rename_term f x).
Proof. unfold terminal,sum;cbn [fold_right rename_term];
 rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticFusedZeroApplicationClosure.both_rename,
 ArithmeticFusedZeroVariable.worker_rename,ArithmeticFusedZeroFrameLeaves.app_worker_rename;reflexivity. Qed.
Lemma model_ren x f:rename_parameters f (model x)=model (rename_term f x).
Proof. unfold model;rewrite ArithmeticTypedModelSyntax.instance_rename,terminal_ren;reflexivity. Qed.
Lemma target_ren x f:rename_term f (target x)=target (rename_term f x).
Proof. unfold target,sum;cbn [fold_right rename_term];
 rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename,
 ArithmeticFusedZeroFrameLeaves.binder_normal_rename,ArithmeticFusedZeroFrameLeaves.app_normal_rename,
 ArithmeticFusedZeroApplicationClosure.capacity_rename,ArithmeticPolynomialWorkerScope.capacity_rename,
 ArithmeticFusedDomainQuotation.capacity_rename,ArithmeticSupportedEnvironmentFrame.typing_limit_rename;
 unfold ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;
 rewrite !terminal_ren,model_ren;reflexivity. Qed.
Lemma terminal_sub x f:subst_term f (terminal x)=terminal (subst_term f x).
Proof. unfold terminal,sum;cbn [fold_right subst_term];
 rewrite ArithmeticScopeCarrier.scope_limit_subst,ArithmeticNormalCallBounds.both_subst,
 ArithmeticGuardedPriceActions.fused_zero_variable_worker_subst,
 ArithmeticGuardedPriceActions.fused_zero_frame_leaves_app_worker_subst;reflexivity. Qed.
Lemma model_sub x f:subst_parameters f (model x)=model (subst_term f x).
Proof. unfold model;rewrite ArithmeticTypedModelSyntax.instance_subst,terminal_sub;reflexivity. Qed.
Lemma target_sub x f:subst_term f (target x)=target (subst_term f x).
Proof. unfold target,sum;cbn [fold_right subst_term];
 rewrite ArithmeticTypedModelSyntax.syntax_limit_subst,ArithmeticTypedModelSyntax.normal_limit_subst,
 ArithmeticGuardedPriceActions.fused_zero_frame_leaves_binder_normal_subst,
 ArithmeticGuardedPriceActions.fused_zero_frame_leaves_app_normal_subst,
 ArithmeticGuardedPriceActions.fused_zero_application_closure_capacity_subst,
 ArithmeticPolynomialWorkerScope.capacity_subst,
 ArithmeticGuardedPriceActions.fused_domain_quotation_capacity_subst;
 unfold ArithmeticSupportedEnvironmentFrame.typing_limit,ArithmeticNormalizedProgram.query;
 rewrite !ArithmeticCallSyntax.invoke_subst,!terminal_sub,model_sub;reflexivity. Qed.
Definition terminal_monotone G x y (H:derives G (Le x y)):
 derives G (Le (terminal x) (terminal y)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (terminal (Var 0))
 G (fun _=>x) (fun _=>y) (fun _=>H)) as P;rewrite !terminal_sub in P;exact P. Defined.
Definition target_monotone G x y (H:derives G (Le x y)):
 derives G (Le (target x) (target y)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (target (Var 0))
 G (fun _=>x) (fun _=>y) (fun _=>H)) as P;rewrite !target_sub in P;exact P. Defined.
Definition helpers G O W h b I:derives G (Le
 (ArithmeticJointWorkerReserve.helper_limit (base O W) b h h)
 (numerics O W h (ArithmeticJointWorkerReserve.data_limit b h) I)).
Proof. unfold numerics;ArithmeticFusedZeroSelection.pick. Defined.
Definition data G O W h D I:derives G (Le D (numerics O W h D I)).
Proof. unfold numerics;ArithmeticFusedZeroSelection.pick. Defined.
Definition input G O W h D I:derives G (Le I (numerics O W h D I)).
Proof. unfold numerics;ArithmeticFusedZeroSelection.pick. Defined.
Definition depth G O W h D I:derives G (Le h (numerics O W h D I)).
Proof. unfold numerics;ArithmeticFusedZeroSelection.pick. Defined.
End ArithmeticFusedReentryCarrier.
Print Assumptions ArithmeticFusedReentryCarrier.target_monotone.
Print Assumptions ArithmeticFusedReentryCarrier.helpers.
