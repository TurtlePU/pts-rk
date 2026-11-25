(** Original recursive premises yield each constructive rule result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportBinders ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionSource ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionRanges.
Module ArithmeticWorkerConstructionRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionSource.ArithmeticWorkerConstructionSource ArithmeticWorkerConstructionInvariant.ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionRanges.ArithmeticWorkerConstructionRanges.
Definition binder_tag lam:=tag (binder_node lam).
Definition sort_result G P r n E a (HM:derives G (conditions P))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TSort a;unary TSort a]))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a])) :
 derives G (replace_result P r n E (unary TSort a) (unary TSort a)).
Proof. apply imp_intro;repeat apply and_intro;
 (eapply sort_range;[apply under;exact HM|apply under;exact H0|apply under;exact HS]). Defined.
Definition variable_result G P Q r n E a i u (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TVar a;u]))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact Q (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (replace_result P r n E (unary TVar a) u).
Proof.
 pose proof (original_fact G P Q EnvGet _ HR HG) as OG.
 apply imp_intro;repeat apply and_intro;
 (eapply variable_range;[apply under;exact HM|apply under;exact H0|apply under;exact HN|apply under;exact OG]).
Defined.
Definition binder_result G P Q lam r n E a b a' b' F (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary (binder_tag lam) a b;binary (binder_tag lam) a' b']))
 (HA:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;a;a']))
 (HS:derives G (fact Q (Succ (worker_bound P)) (slot EnvShift) [E;F]))
 (HB:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;lifted F;b;b'])) :
 derives G (replace_result P r n E (binary (binder_tag lam) a b) (binary (binder_tag lam) a' b')).
Proof.
 pose proof (replace_induction G P Q r n E a a' HR HA) as IA.
 pose proof (replace_induction G P Q r (Succ n) (lifted F) b b' HR HB) as IB.
 pose proof (original_fact G P Q EnvShift _ HR HS) as OS.
 assert (BF:derives G (Le (lifted F) (worker_bound P))) by
  (apply reflects;exact (field_bound G Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;lifted F;b;b'] 2 HB)).
 apply imp_intro;repeat apply and_intro;
 (eapply binder_range;[apply under;exact HM|apply under;exact H0|apply under;exact IA|apply under;exact IB|apply under;exact OS|apply under;exact BF|apply here]).
Defined.
Definition application_result G P Q r n E f u f' u' v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary TApp f u;v]))
 (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
 (HU:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
 (HA:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v])) : derives G (replace_result P r n E (binary TApp f u) v).
Proof.
 pose proof (replace_induction G P Q r n E f f' HR HF) as IF.
 pose proof (replace_induction G P Q r n E u u' HR HU) as IU.
 pose proof (apply_induction G P Q r n f' u' v HR HA) as IA.
 pose proof (original_fact G P Q Replace _ HR HF) as OF.
 pose proof (original_fact G P Q Replace _ HR HU) as OU.
 apply imp_intro;repeat apply and_intro;
 (eapply application_range;[apply under;exact HM|apply under;exact H0|apply under;exact OF|apply under;exact OU|apply under;exact IF|apply under;exact IU|apply under;exact IA|apply here]).
Defined.
Definition neutral_result G P q r n f u (HM:derives G (conditions P))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;unary (kind_tag q) f;u;binary TApp (unary (kind_tag q) f) u])) :
 derives G (apply_result P r n (unary (kind_tag q) f) u (binary TApp (unary (kind_tag q) f) u)).
Proof. apply imp_intro,imp_intro;eapply neutral_range;
 [apply under,under;exact HM|apply under,under;exact H0|apply under,here|apply here]. Defined.
Definition beta_result G P Q r n a t u v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;n;binary TLam a t;u;v]))
 (HS:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v])) :
 derives G (apply_result P (Succ r) n (binary TLam a t) u v).
Proof.
 pose proof (substitute_induction G P Q r Zero n t u v HR HS) as IH.
 apply imp_intro,imp_intro;eapply beta_range;
 [apply under,under;exact HM|apply under,under;exact H0|apply under,under;exact IH|apply here].
Defined.
Definition substitution_result G P Q r m n t u v E (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (H0:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v]))
 (HP:derives G (fact Q (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (HRP:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Add m n;E;t;v])) : derives G (substitute_result P r m n t u v).
Proof.
 pose proof (original_fact G P Q Push _ HR HP) as OP.
 pose proof (replace_induction G P Q r (Add m n) E t v HR HRP) as IH.
 apply imp_intro;eapply substitution_range;
 [apply under;exact HM|apply under;exact H0|apply under;exact OP|apply under;exact IH|apply here].
Defined.
End ArithmeticWorkerConstructionRules.
Print Assumptions ArithmeticWorkerConstructionRules.binder_result.
Print Assumptions ArithmeticWorkerConstructionRules.application_result.
Print Assumptions ArithmeticWorkerConstructionRules.substitution_result.
