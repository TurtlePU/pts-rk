(** Complete physical product/lambda parents from their actual retained
    child outputs.  Computation, output bounds, and guarded typing refer to
    the same two witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureCompactChoice ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFuturePhysicalShift
 ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureComputedEntry
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedAssembly
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedBinderAssembly ArithmeticSupportedLiftResult
 ArithmeticSupportedEnvironmentComparison ArithmeticFusedZeroSelection ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
Module ArithmeticFusedFutureGuardedParent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Local Abbreviation sort g:=(unary TSort g).
Local Abbreviation strong s v:=(ArithmeticFusedFutureGuardedResult.point (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)).
Section Parent.
Variables (G:list formula) (O N:parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (maps:ArithmeticOffsetEnvironmentSetup.parameters) (a:ArithmeticFusedFutureBinderChoice.tables)
 (R0 Nc Rw Iw:term) (q:nat->term) (C0 D0 w h:term) (v:frame).
Let width0:=ArithmeticFusedFutureLiftedBudget.width w h.
Let m:=ArithmeticFusedFutureMapChoice.visible width0 h.
Let allowance:=ArithmeticFusedEnvironmentWidth.limit m.
Let credit:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let s:=Setup O N W maps a R0 Nc Rw Iw q C0 D0 width0 m credit h.
Let S:=classifier s.
Let K:=ArithmeticWorkerConstructionSetup.source W.
Let tr:=ArithmeticWorkerConstructionSetup.transport W.
Hypotheses
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded maps W width0 h))
 (old:derives G (start s v)) (retained:derives G (stored_for true s v))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor S) w))
 (profile:derives G (ArithmeticFusedFutureBinderReturn.state s v w))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions
  (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v)))).
Let store:=ArithmeticFusedFutureGuardedFrame.ordinary_storage G s v retained.
Let allocation:=ArithmeticFusedFuturePhysicalChild.allocated G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund old window.
Let environment:=ArithmeticFusedFuturePhysicalChild.environment G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund old store profile window.
Definition paid:derives G (Le allowance credit).
Proof. unfold credit,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Definition resources t A (typed:derives G (typing S (arity v) (domain v) t A)):
 derives G (ArithmeticFusedFutureComputedEntry.resources (local s v) tr allowance t A).
Proof. exact (and_left _ _ _ (ArithmeticFusedFuturePhysicalChild.prepared G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit fund old small profile window t A paid typed)). Defined.
Variables (A Y H0:term) (a0:nat->term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v a0.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Hypotheses (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a0)))
 (lifted:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A Y a0 H0))
 (next:derives G (start child after)) (by0:derives G (Le Y allowance)).
Definition ordinary_shift:derives G (ArithmeticFusedFutureTypedBinder.shifted s v A Y a0 H0).
Proof. apply and_intro;[exact (and_left _ _ _ lifted)|].
 eapply (ArithmeticSupportedEnvironmentComparison.environment true);exact (and_right _ _ _ lifted). Defined.
Let shift:=ArithmeticFusedFuturePhysicalShift.target G s v w A Y H0 (remaining v) (insertion v) a0 old fund profile small fresh ordinary_shift.
Definition scope_credit:derives G (Le (ArithmeticPolynomialWorkerScope.capacity allowance) credit).
Proof. unfold credit,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Definition read_credit:derives G (Le (ArithmeticFusedDomainQuotation.capacity allowance) credit).
Proof. unfold credit,ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. Defined.
Definition product_concrete b Z V V0 g gi bg bi gg ggi
 (typed:derives G (typing S (arity v) (domain v) (binary TPi A b) (sort gg)))
 (domain:derives G (strong s v A (sort g) Y V0))
 (body:derives G (strong child after b (sort bg) Z V))
 (na:derives G (ArithmeticFusedBinderAssembly.grade S g gi))
 (nb:derives G (ArithmeticFusedBinderAssembly.grade S bg bi))
 (ng:derives G (ArithmeticFusedBinderAssembly.grade S gg ggi))
 (mx:derives G (ArithmeticFusedBinderAssembly.maximum S gi bi ggi))
 (bz:derives G (Le Z allowance)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  allowance (binary TPi A b) (sort gg)).
Proof.
 pose proof (ArithmeticFusedFuturePhysicalAssembly.product G O N W maps a R0 Nc Rw Iw q C0 D0 w h v fund old store small profile window
  A b Y H0 (remaining v) (insertion v) a0 fresh ordinary_shift Z V0 V g gi bg bi gg ggi typed
  (and_left _ _ _ domain) (and_left _ _ _ body) na nb ng mx by0 bz) as computed.
 pose proof (ArithmeticFusedFutureGuardedAssembly.product G s v A Y H0 (insertion v) a0 old next ltac:(field profile)
  by0 scope_credit read_credit b Z V V0 g gi bg bi gg ggi domain na body nb ng mx) as future.
 eapply (ArithmeticFusedFutureGuardedCompletion.product G s v tr allowance allowance eq_refl eq_refl old allocation
  (and_left _ _ _ environment) A b Y Z H0 gg).
 - exact (resources _ _ typed).
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ domain))).
 - exact shift.
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ body))).
 - exact computed.
 - exact future.
Defined.
Definition abstraction_concrete b t Z U V Vt V0 g gi bg bi
 (typed:derives G (typing S (arity v) (domain v) (binary TLam A t) (binary TPi A b)))
 (domain:derives G (strong s v A (sort g) Y V0))
 (codomain:derives G (strong child after b (sort bg) Z V))
 (body:derives G (strong child after t b U Vt))
 (na:derives G (ArithmeticFusedBinderAssembly.grade S g gi))
 (nb:derives G (ArithmeticFusedBinderAssembly.grade S bg bi))
 (bz:derives G (Le Z allowance)) (bu:derives G (Le U allowance))
 (ne:derives G (ArithmeticHereditaryNormalSyntax.environment K (depth after) (env after))):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  allowance (binary TLam A t) (binary TPi A b)).
Proof.
 pose proof (ArithmeticFusedFuturePhysicalAssembly.abstraction G O N W maps a R0 Nc Rw Iw q C0 D0 w h v fund old store small profile window
  A b Y H0 (remaining v) (insertion v) a0 fresh ordinary_shift t Z U V0 V Vt g gi bg bi typed
  (and_left _ _ _ domain) (and_left _ _ _ codomain) (and_left _ _ _ body) na nb by0 bz bu) as computed.
 pose proof (ArithmeticFusedFutureGuardedAssembly.abstraction G s v A Y H0 (insertion v) a0 old next ltac:(field profile)
  by0 scope_credit read_credit b t Z U V Vt V0 g gi bg bi domain na codomain body nb ne) as future.
 eapply (ArithmeticFusedFutureGuardedCompletion.abstraction G s v tr allowance allowance eq_refl eq_refl old allocation
  (and_left _ _ _ environment) A b t Y Z U H0).
 - exact (resources _ _ typed).
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ domain))).
 - exact shift.
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ codomain))).
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ body))).
 - exact computed.
 - exact future.
Defined.
End Parent.
Section Generic.
Variables (G:list formula) (s:setup) (v:frame) (w A Y H0:term) (a0:nat->term).
Let S:=classifier s.
Let K:=ArithmeticWorkerConstructionSetup.source (worker s).
Let allowance:=ArithmeticFusedEnvironmentWidth.limit (bound s).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v a0.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Hypotheses
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (hp:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (old:derives G (start s v)) (retained:derives G (stored_for true s v))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor S) w))
 (profile:derives G (ArithmeticFusedFutureBinderReturn.state s v w))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions
  (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a0)))
 (lifted:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A Y a0 H0))
 (next:derives G (start child after)) (by0:derives G (Le Y allowance)).
Definition product b Z V V0 g gi bg bi gg ggi
 (typed:derives G (typing S (arity v) (domain v) (binary TPi A b) (sort gg)))
 (domain:derives G (strong s v A (sort g) Y V0))
 (body:derives G (strong child after b (sort bg) Z V))
 (na:derives G (ArithmeticFusedBinderAssembly.grade S g gi))
 (nb:derives G (ArithmeticFusedBinderAssembly.grade S bg bi))
 (ng:derives G (ArithmeticFusedBinderAssembly.grade S gg ggi))
 (mx:derives G (ArithmeticFusedBinderAssembly.maximum S gi bi ggi))
 (bz:derives G (Le Z allowance)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  allowance (binary TPi A b) (sort gg)).

Proof.
 destruct s as [O N W maps a R0 Nc Rw Iw q C0 D0 width0 m credit h].
 cbn [width bound price duration] in hw,hm,hp;subst width0 m credit.
 exact (product_concrete G O N W maps a R0 Nc Rw Iw q C0 D0 w h v fund old retained small profile window
  A Y H0 a0 fresh lifted next by0 b Z V V0 g gi bg bi gg ggi typed domain body na nb ng mx bz).
Defined.
Definition abstraction b t Z U V Vt V0 g gi bg bi
 (typed:derives G (typing S (arity v) (domain v) (binary TLam A t) (binary TPi A b)))
 (domain:derives G (strong s v A (sort g) Y V0))
 (codomain:derives G (strong child after b (sort bg) Z V))
 (body:derives G (strong child after t b U Vt))
 (na:derives G (ArithmeticFusedBinderAssembly.grade S g gi))
 (nb:derives G (ArithmeticFusedBinderAssembly.grade S bg bi))
 (bz:derives G (Le Z allowance)) (bu:derives G (Le U allowance))
 (ne:derives G (ArithmeticHereditaryNormalSyntax.environment K (depth after) (env after))):
 derives G (ArithmeticFusedFutureGuardedResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  allowance (binary TLam A t) (binary TPi A b)).

Proof.
 destruct s as [O N W maps a R0 Nc Rw Iw q C0 D0 width0 m credit h].
 cbn [width bound price duration] in hw,hm,hp;subst width0 m credit.
 exact (abstraction_concrete G O N W maps a R0 Nc Rw Iw q C0 D0 w h v fund old retained small profile window
  A Y H0 a0 fresh lifted next by0 b t Z U V Vt V0 g gi bg bi typed domain codomain body na nb bz bu ne).
Defined.
End Generic.
End ArithmeticFusedFutureGuardedParent.
Print Assumptions ArithmeticFusedFutureGuardedParent.product.
Print Assumptions ArithmeticFusedFutureGuardedParent.abstraction.
