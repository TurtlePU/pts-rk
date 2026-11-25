(** Choose the compact worker, its map tables and its two physical prefixes
    after fixing the source and the duration of the single substitution. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticHereditaryNormalSetup ArithmeticOffsetEnvironmentSetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedFuturePhysicalRoot
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticOffsetIdentityBudget ArithmeticFusedFutureFamilyLeaves.
From Stdlib Require Import Lists.List.
Module ArithmeticFusedOuterChoice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation w0:=ArithmeticFusedFutureLiftedBudget.width.
Local Abbreviation b0:=ArithmeticFusedFutureMapChoice.visible.
Local Abbreviation cr:=ArithmeticFusedFuturePhysicalAssembly.credit_limit.
Definition choice G O C D w h goal
 (next:forall J f, mv G J f->forall maps W a,
 derives J (ArithmeticFusedFutureCompactChoice.funded maps W (w0 (rn f w) (rn f h)) (rn f h))->
 derives J (ArithmeticFusedFutureBinderChoice.chosen (rename_parameters f O) W (rn f C) (rn f D)
 (w0 (rn f w) (rn f h)) (b0 (w0 (rn f w) (rn f h)) (rn f h))
 (cr (b0 (w0 (rn f w) (rn f h)) (rn f h))) (rn f h) a)->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 apply (ArithmeticFusedFutureCompactChoice.construct G (w0 w h) h goal).
 intros J f move maps W funded. rewrite ArithmeticFusedFutureLiftedBudget.width_ren in funded.
 pose (O1:=rename_parameters f O). pose (w1:=w0 (rn f w) (rn f h)). pose (b1:=b0 w1 (rn f h)).
 eapply (ArithmeticFusedFutureBinderChoice.construct J O1 W (rn f C) (rn f D) w1 b1 (cr b1) (rn f h)).
 intros K g step a chosen. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (step _ funded) as fund. rewrite ArithmeticFusedFutureCompactChoice.funded_ren,ArithmeticFusedFutureLiftedBudget.width_ren,
   !ArithmeticEquality.rename_term_comp in fund.
 unfold O1,b1,w1 in chosen. rewrite ArithmeticFusedFutureGuardedCompletion.credit_ren,ArithmeticFusedFutureMapChoice.visible_ren,
  ArithmeticFusedFutureLiftedBudget.width_ren,!ArithmeticEquality.rename_term_comp in chosen.
 eapply (next K (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move step) _ _ a);[exact fund|].
 assert (model_eq:rename_parameters g (rename_parameters f O)=rename_parameters (fun i=>g (f i)) O).
 { unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp. }
 rewrite model_eq in chosen;exact chosen.
Defined.
Lemma basis_ren O T K S k n en f:
 rn f (ArithmeticFusedFuturePhysicalRoot.basis O T K S k n en)=
 ArithmeticFusedFuturePhysicalRoot.basis (rename_parameters f O) (rename_parameters f T) (rename_parameters f K)
 (rename_parameters f S) (rn f k) (rn f n) (rn f en).
Proof.
 unfold ArithmeticFusedFuturePhysicalRoot.basis;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term].
 rewrite ArithmeticFusedFutureFamilyLeaves.floor_ren,!ArithmeticOffsetIdentityBudget.reserve_ren,!ArithmeticFusedZeroSelectionActions.old_ren;reflexivity.
Qed.
End ArithmeticFusedOuterChoice.
Print Assumptions ArithmeticFusedOuterChoice.choice.
