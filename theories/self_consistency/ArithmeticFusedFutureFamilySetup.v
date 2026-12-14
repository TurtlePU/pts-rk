(** Fixed model and numerical data for the actual typing family. An
    arbitrary accepted sixteen-coordinate frame reconstructs the physical
    execution context; no child-output premise is added to that frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureMapChoice ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFuturePhysicalChild ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyLeaves ArithmeticFusedFutureFamilyInduction
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureBinderChoice ArithmeticFusedEnvironmentWidth ArithmeticFusedZeroSelection.
Module ArithmeticFusedFutureFamilySetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition requirements s k0 n0 w e Z:=And (conditions (origin s))
 (And (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))
 (And (ArithmeticFusedFutureFamilyInstance.common s k0 n0)
 (And (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w)
 (And (ArithmeticFusedFutureFamilyBinder.root s n0)
 (And (Le (Add (ArithmeticFusedFutureBinderChoice.source (origin s)) e) (duration s))
 (ArithmeticFusedFutureFamilyContext.capacities s w Z)))))).
Record configured G s k0 n0 w e Z:=Configured {
 width_eq:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s);
 bound_eq:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s);
 price_eq:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s);
 evidence:derives G (requirements s k0 n0 w e Z) }.
Arguments width_eq {G s k0 n0 w e Z} _.
Arguments bound_eq {G s k0 n0 w e Z} _.
Arguments price_eq {G s k0 n0 w e Z} _.
Arguments evidence {G s k0 n0 w e Z} _.
Lemma requirements_ren s k0 n0 w e Z f:rename_formula f (requirements s k0 n0 w e Z)=
 requirements (move_setup f s) (rename_term f k0) (rename_term f n0) (rename_term f w) (rename_term f e) (rename_term f Z).
Proof.
 unfold requirements;cbn [rename_formula rename_term].
 rewrite conditions_rename,ArithmeticFusedFutureCompactChoice.funded_ren,ArithmeticFusedFutureFamilyInstance.common_ren,
  ArithmeticFusedFutureFamilyLeaves.floor_ren,class_ren,ArithmeticFusedFutureFamilyContext.root_ren,
  ArithmeticFusedFutureBinderChoice.source_ren,ArithmeticFusedFutureFamilyContext.capacities_ren;reflexivity.
Qed.
Definition transport G J f s k0 n0 w e Z
 (move:forall X,derives G X->derives J (rename_formula f X)) (M:configured G s k0 n0 w e Z):
 configured J (move_setup f s) (rename_term f k0) (rename_term f n0) (rename_term f w) (rename_term f e) (rename_term f Z).
Proof.
 constructor.
 - change (rename_term f (width s)=ArithmeticFusedFutureLiftedBudget.width (rename_term f w) (rename_term f (duration s))).
   rewrite (width_eq M),ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rename_term f (bound s)=ArithmeticFusedFutureMapChoice.visible (rename_term f (width s)) (rename_term f (duration s))).
   rewrite (bound_eq M),ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - change (rename_term f (price s)=ArithmeticFusedFuturePhysicalAssembly.credit_limit (rename_term f (bound s))).
   rewrite (price_eq M),ArithmeticFusedFutureGuardedCompletion.credit_ren;reflexivity.
 - rewrite <-requirements_ren;apply move,evidence,M.
Defined.
Definition at_frame G s k0 n0 w e Z a k C (M:configured G s k0 n0 w e Z)
 (bounds:forall i,i<16->derives G (Le (a i) Z))
 (state:derives G (ArithmeticFusedFutureFrameFamily.state (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z) a k C)):
 ArithmeticFusedFutureFamilyContext.ready G (ArithmeticFusedFutureFamilyInstance.at_setup s a)
 (ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 e a k C) w Z.
Proof.
 pose proof (evidence M) as h.
 constructor;[exact (width_eq M)|exact (bound_eq M)|exact (price_eq M)|reflexivity| |].
 - intro i;destruct i;cbn [ArithmeticFusedFutureFamilyContext.law].
   + field h.
   + field h.
   + eapply ArithmeticFusedFutureFamilyInstance.restore;[field h|exact state].
   + exact (ArithmeticFusedFutureFamilyInstance.stored G s k0 n0 w e Z a k C state).
   + field h.
   + field state.
   + exact (ArithmeticFusedFutureFamilyInstance.window G s k0 n0 w e Z a k C ltac:(field h) state).
   + field h.
   + field h.
   + field h.
 - intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];try lia;
   apply bounds;lia.
Defined.
Definition leaves G s k0 n0 w e Z (M:configured G s k0 n0 w e Z):
 ArithmeticFusedFutureFamilyInduction.ready G (ArithmeticFusedFutureFamilyInstance.family s k0 n0 w e Z).
Proof.
 eapply ArithmeticFusedFutureFamilyInduction.Ready;[exact (width_eq M)|exact (bound_eq M)| | | | |].
 - field (evidence M).
 - field (evidence M).
 - field (evidence M).
 - field (evidence M).
 - rewrite (price_eq M);unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick.
Defined.
End ArithmeticFusedFutureFamilySetup.
Print Assumptions ArithmeticFusedFutureFamilySetup.at_frame.
Print Assumptions ArithmeticFusedFutureFamilySetup.leaves.
