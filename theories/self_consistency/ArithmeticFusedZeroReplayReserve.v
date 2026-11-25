(** The existing rank-one replay price already funds rank-zero replay.
    Its reset component contains the three required zero-worker ceilings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticHereditaryNormalSetup
 ArithmeticUniformRawReplacement ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax ArithmeticFusedZeroReentry
 ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderBudget ArithmeticFusedRankOneResetReplay ArithmeticFusedRankOneReplaySyntax
 ArithmeticParallelPassBudget.
Module ArithmeticFusedZeroReplayReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation price:=ArithmeticFusedRankOneReplaySyntax.cost.
Local Abbreviation sibling:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation width:=ArithmeticFusedRankOneResetReplay.width.
Local Abbreviation raw_size:=ArithmeticUniformRawReplacement.size.
Local Abbreviation zero_scope:=ArithmeticFusedZeroReentry.scope_limit.
Local Abbreviation normal_size:=ArithmeticRawNormalRecoverySyntax.limit.
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].
Definition original_bound G m:derives G (Le m (width (sibling m))).
Proof.
 eapply transitive with (t:=ArithmeticFusedRankOneReplaySyntax.visible m).
 - unfold ArithmeticFusedRankOneReplaySyntax.visible,ArithmeticFusedZeroBinderBudget.data;
   eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive with (t:=sibling m);[apply ArithmeticAdditionCancellation.extend_right|].
   unfold width,ArithmeticFusedRankOneResetReplay.width;ArithmeticFusedZeroSelection.pick.
Defined.
Definition raw_monotone G a b (H:derives G (Le a b)):derives G (Le (raw_size a) (raw_size b)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (raw_size (Var 0)) G (fun _=>a) (fun _=>b) (fun _=>H)) as P;
 rewrite !ArithmeticUniformRawReplacement.size_subst in P;exact P. Defined.
Definition worker_monotone G a b (H:derives G (Le a b)):
 derives G (Le (ArithmeticJointApplicationBounds.limit (raw_size a)) (ArithmeticJointApplicationBounds.limit (raw_size b))).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (ArithmeticJointApplicationBounds.limit (raw_size (Var 0))) G (fun _=>a) (fun _=>b) (fun _=>H)) as P;
 rewrite !ArithmeticJointApplicationBounds.limit_subst,!ArithmeticUniformRawReplacement.size_subst in P;exact P. Defined.
Lemma scope_sub a f:subst_term f (zero_scope a)=zero_scope (subst_term f a).
Proof. unfold zero_scope,ArithmeticFusedZeroReentry.scope_limit;rewrite ArithmeticCallSyntax.invoke_subst;cbn [List.map];
 rewrite ArithmeticUniformRawReplacement.size_subst;reflexivity. Qed.
Definition normal_monotone G a b (H:derives G (Le a b)):derives G (Le (normal_size (zero_scope a)) (normal_size (zero_scope b))).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (normal_size (zero_scope (Var 0))) G (fun _=>a) (fun _=>b) (fun _=>H)) as P;
 rewrite !ArithmeticRawNormalRecoverySyntax.limit_subst,!scope_sub in P;exact P. Defined.
Definition reset_component G m:derives G (Le (ArithmeticFusedRankOneResetReplay.cost (sibling m)) (price m)).
Proof. unfold price,ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick. Defined.
Definition syntax_price G m:derives G (Le (raw_size m) (price m)).
Proof. eapply transitive;[exact (raw_monotone _ _ _ (original_bound G m))|].
 eapply transitive;[|exact (reset_component G m)].
 unfold ArithmeticFusedRankOneResetReplay.cost,ArithmeticFusedRankOneResetReplay.value;ArithmeticFusedZeroSelection.pick.
Defined.
Definition worker_price G m:derives G (Le (ArithmeticJointApplicationBounds.limit (raw_size m)) (price m)).
Proof. eapply transitive;[exact (worker_monotone _ _ _ (original_bound G m))|].
 eapply transitive;[|exact (reset_component G m)].
 unfold ArithmeticFusedRankOneResetReplay.cost,ArithmeticFusedRankOneResetReplay.value;ArithmeticFusedZeroSelection.pick.
Defined.
Definition normal_price G m:derives G (Le (normal_size (zero_scope m)) (price m)).
Proof. eapply transitive;[exact (normal_monotone _ _ _ (original_bound G m))|].
 eapply transitive;[|exact (reset_component G m)].
 unfold ArithmeticFusedRankOneResetReplay.cost;ArithmeticFusedZeroSelection.pick.
Defined.
Definition from_limits G N m (BS:derives G (Le (price m) (syntax_bound N)))
 (BW:derives G (Le (price m) (worker_bound N))) (BN:derives G (Le (price m) (normal_bound N))):
 derives G (ArithmeticFusedZeroReentry.reserve N m).
Proof. apply and_intro;[eapply transitive;[apply syntax_price|exact BS]|apply and_intro];
 [eapply transitive;[apply worker_price|exact BW]|eapply transitive;[apply normal_price|exact BN]]. Defined.
Definition from_rank_one G S N m (H:derives G (ArithmeticFusedRankOneReplaySyntax.room S N m)):
 derives G (ArithmeticFusedZeroReentry.reserve N m).
Proof. eapply from_limits;getH H. Defined.
End ArithmeticFusedZeroReplayReserve.
Print Assumptions ArithmeticFusedZeroReplayReserve.from_rank_one.
