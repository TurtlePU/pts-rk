(** Evaluate an original subject and the formation of its classifier at the
    same physical single-substitution frame. The two evaluations name the
    same classifier by compact-worker functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryFunctionality ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticSourceTypedEndpoint
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedNumerics ArithmeticFusedBinderAssembly
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureComputedEntry ArithmeticFusedOuterBinderInputs
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedEnvironmentWidth ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterEndpointPair.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation sort := (unary TSort).
Local Abbreviation compact s v t u := (ArithmeticTypedEnvironmentSyntax.replaced
 (ArithmeticWorkerConstructionSetup.source (worker s)) (Succ Zero) (depth v) (env v) t u).
Local Abbreviation point := ArithmeticFusedOuterBinderInputs.point.
Local Abbreviation result := ArithmeticFusedOuterBinderInputs.result.
Local Abbreviation typed s v u V c := (ArithmeticSourceTypedEndpoint.typed (interpretation s) (depth v) (context v) u V c).
Definition endpoints s v t B u V c := And (compact s v t u) (And (compact s v B V) (typed s v u V c)).
Lemma endpoints_ren s v t B u V c f:rename_formula f (endpoints s v t B u V c)=
 endpoints (move_setup f s) (move_frame f v) (rename_term f t) (rename_term f B)
 (rename_term f u) (rename_term f V) (rename_term f c).
Proof. unfold endpoints;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.replaced_rename,
 ArithmeticSourceTypedEndpoint.typed_ren,interp_ren;reflexivity. Qed.
Definition at_points G O s v g t B c u V V' U
 (model:derives G (conditions (ArithmeticWorkerConstructionSetup.source (worker s))))
 (subject:derives G (point O s v g t B u V))
 (classifier:derives G (point O s v g B (sort c) V' U)):
 derives G (endpoints s v t B u V c).
Proof.
 pose (left:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ subject))).
 pose (right:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ classifier))).
 pose (output:=and_left _ _ _ left). pose (formation:=and_left _ _ _ right).
 pose (ct:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ left))).
 pose (cB:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ left)))).
 pose (cB':=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ right))).
 pose (cU:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ right)))).
 pose (K:=ArithmeticWorkerConstructionSetup.source (worker s)).
 pose (hm:=ArithmeticFusedBinderAssembly.functional G K model).
 pose (same:=ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker K) (Succ Zero)
  (depth v) (env v) B V' V hm cB' cB).
 pose (fixed:=symmetry _ _ _ (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker K)
  (Succ Zero) (depth v) (env v) c U hm cU)).
 apply and_intro;[exact ct|apply and_intro;[exact cB|]].
 unfold ArithmeticSourceTypedEndpoint.typed;apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ output)))|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ output))))|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formation)))].
   repeat first [split|apply eq_reflexivity|exact same|exact fixed|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formation))))].
   repeat first [split|apply eq_reflexivity|exact same|exact tt].
Defined.
Definition with_classifier G O s v g t B c u V
 (model:derives G (conditions (ArithmeticWorkerConstructionSetup.source (worker s))))
 (subject:derives G (point O s v g t B u V)) (classifier:derives G (result O s v g B (sort c))):
 derives G (endpoints s v t B u V c).
Proof.
 eapply ArithmeticFusedOuterBinderInputs.open_result;[exact classifier|].
 intros J f mv y w by0 bw cls. rewrite endpoints_ren.
 pose proof (mv _ subject) as subj;rewrite ArithmeticFusedOuterBinderInputs.point_ren in subj.
 pose proof (mv _ model) as high;rewrite conditions_rename in high.
 rewrite ArithmeticArgumentPruning.unary_rename in cls.
 eapply at_points;[exact high|exact subj|exact cls].
Defined.
Definition both G O s v g t B c X (model:derives G (conditions (ArithmeticWorkerConstructionSetup.source (worker s))))
 (subject:derives G (result O s v g t B)) (classifier:derives G (result O s v g B (sort c)))
 (use:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f -> forall u V,
 derives J (Le u (ArithmeticFusedEnvironmentWidth.limit (bound (move_setup f s)))) ->
 derives J (Le V (ArithmeticFusedEnvironmentWidth.limit (bound (move_setup f s)))) ->
 derives J (endpoints (move_setup f s) (move_frame f v) (rename_term f t) (rename_term f B) u V (rename_term f c)) ->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedOuterBinderInputs.open_result;[exact subject|].
 intros J f mv u V bu bv subj.
 pose proof (mv _ classifier) as formation;rewrite ArithmeticFusedOuterBinderInputs.result_ren,ArithmeticArgumentPruning.unary_rename in formation.
 pose proof (mv _ model) as high;rewrite conditions_rename in high.
 eapply (use J f mv u V bu bv).
 eapply with_classifier;[exact high|exact subj|exact formation].
Defined.
End ArithmeticFusedOuterEndpointPair.
Print Assumptions ArithmeticFusedOuterEndpointPair.at_points.
Print Assumptions ArithmeticFusedOuterEndpointPair.both.
