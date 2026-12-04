(** Transport the selected numeric dimensions into the actual scopes of
    finite arithmetic model witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticCallSyntax ArithmeticHereditaryNormalSetup
 ArithmeticNumericEnvelopes ArithmeticRawNormalRecoverySyntax ArithmeticScopeCarrier ArithmeticFusedOffsetObserver ArithmeticFusedZeroBinderBudget
 ArithmeticFusedZeroReentry ArithmeticUniformRawReplacement ArithmeticJointApplicationBounds ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticFusedZeroInitialFrame ArithmeticJointWorkerReserve ArithmeticSupportedLiftActions
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroVariable ArithmeticFusedZeroApplicationClosure
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticTypingOffsetLimitActions.
Module ArithmeticFusedZeroSelectionActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Lemma budget_data x y f:rename_term f (ArithmeticFusedZeroBinderBudget.data x y)=ArithmeticFusedZeroBinderBudget.data (rename_term f x) (rename_term f y).
Proof. reflexivity. Qed.
Lemma seed x y f:rename_term f (ArithmeticFusedZeroBinderBudget.seed x y)=ArithmeticFusedZeroBinderBudget.seed (rename_term f x) (rename_term f y).
Proof. unfold ArithmeticFusedZeroBinderBudget.seed,ArithmeticFusedZeroReentry.scope_limit,ArithmeticFusedZeroReentry.size.
 cbn [rename_term];rewrite ArithmeticJointApplicationBounds.limit_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticCallSyntax.invoke_rename;
 cbn [map];rewrite !ArithmeticUniformRawReplacement.size_rename,budget_data;reflexivity. Qed.
Lemma old_ren O f:rename_term f (old O)=old (rename_parameters f O).
Proof. unfold old;cbn [sum fold_right rename_term];rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,!ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma entry_ren O k n E f:rename_term f (entry O k n E)=entry (rename_parameters f O) (rename_term f k) (rename_term f n) (rename_term f E).
Proof. unfold entry;cbn [sum fold_right rename_term];rewrite old_ren;reflexivity. Qed.
Lemma work_ren O K k n E L f:rename_term f (work O K k n E L)=work (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f n) (rename_term f E) (rename_term f L).
Proof. unfold work;cbn [sum fold_right rename_term];rewrite seed,entry_ren;reflexivity. Qed.
Lemma log_ren O K k C n D E L f:rename_term f (log O K k C n D E L)=log (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold log;cbn [sum fold_right rename_term];unfold ArithmeticFusedZeroInitialFrame.log_start,ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent;cbn [rename_term];rewrite work_ren;reflexivity. Qed.
Lemma base_ren O K k n E L f:rename_term f (base O K k n E L)=base (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f n) (rename_term f E) (rename_term f L).
Proof. unfold base;cbn [sum fold_right rename_term];rewrite old_ren,ArithmeticTypedModelSyntax.model_limit_rename,work_ren;reflexivity. Qed.
Lemma data_ren O K k C n D E L f:rename_term f (data O K k C n D E L)=data (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold data;cbn [sum fold_right rename_term];rewrite ArithmeticSupportedLiftActions.data_limit_rename,log_ren;reflexivity. Qed.
Lemma helpers_ren O K k C n D E L f:rename_term f (helpers O K k C n D E L)=helpers (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold helpers;cbn [sum fold_right rename_term];rewrite ArithmeticSupportedLiftActions.helper_limit_rename,base_ren,log_ren;reflexivity. Qed.
Lemma width_ren O k n E f:rename_term f (width O k n E)=width (rename_parameters f O) (rename_term f k) (rename_term f n) (rename_term f E).
Proof. unfold width;cbn [sum fold_right rename_term];rewrite ArithmeticUniformRawReplacement.size_rename,budget_data,entry_ren;reflexivity. Qed.
Lemma terminal_size_ren O K k C n D E L f:rename_term f (terminal_size O K k C n D E L)=terminal_size (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold terminal_size;cbn [sum fold_right rename_term];rewrite ArithmeticFusedZeroFrameProvider.seed_ren,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticFusedZeroApplicationClosure.both_rename,ArithmeticFusedZeroVariable.worker_rename,ArithmeticFusedZeroFrameLeaves.app_worker_rename,base_ren,log_ren,width_ren;reflexivity. Qed.
Lemma source_syntax_size_ren O K k C n D E L f:rename_term f (source_syntax_size O K k C n D E L)=source_syntax_size (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold source_syntax_size;cbn [sum fold_right rename_term];rewrite ArithmeticTypingOffsetLimitActions.output_rename,ArithmeticSupportedLiftActions.floor_rename,old_ren,helpers_ren,data_ren;reflexivity. Qed.
Lemma source_normal_size_ren O K k C n D E L f:rename_term f (source_normal_size O K k C n D E L)=source_normal_size (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold source_normal_size;cbn [sum fold_right rename_term];rewrite ArithmeticTypingOffsetLimitActions.output_aux_rename,ArithmeticSupportedLiftActions.floor_rename,old_ren,helpers_ren,data_ren;reflexivity. Qed.
Lemma syntax_ren P f:rename_term f (syntax_bound P)=syntax_bound (rename_parameters f P). Proof. reflexivity. Qed.
Lemma normal_ren P f:rename_term f (normal_bound P)=normal_bound (rename_parameters f P). Proof. reflexivity. Qed.
Lemma target_size_ren O K k C n D E L f:rename_term f (target_size O K k C n D E L)=target_size (rename_parameters f O) (rename_parameters f K) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f L).
Proof. unfold target_size;cbn [sum fold_right rename_term];rewrite source_syntax_size_ren,source_normal_size_ren,ArithmeticFusedZeroFrameLeaves.binder_normal_rename,ArithmeticFusedZeroFrameLeaves.app_normal_rename,ArithmeticFusedZeroApplicationClosure.capacity_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;cbn [rename_term];rewrite !width_ren,!data_ren;rewrite !(syntax_ren (terminal_instance _ _ _ _ _ _ _ _)),!(normal_ren (terminal_instance _ _ _ _ _ _ _ _));unfold terminal_instance;rewrite !ArithmeticTypedModelSyntax.instance_rename,terminal_size_ren;reflexivity. Qed.
End ArithmeticFusedZeroSelectionActions.
Print Assumptions ArithmeticFusedZeroSelectionActions.target_size_ren.
