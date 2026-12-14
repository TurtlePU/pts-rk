(** The physical target prefix already pays for a dependent substitution/readback
    square. Its temporary worker contains both the compact traces and the original
    application's typing-normality calculation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticStructuralCallBounds ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticCallSyntax ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticWorkerConstructionSetup
 ArithmeticFusedZeroSelection ArithmeticFusedZeroApplicationClosure ArithmeticFusedReentryCarrier
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureObserverChoice
 ArithmeticElementaryNormalTypeNaturality ArithmeticTypingOffsetParameters ArithmeticFusedZeroPrefixReady.
Module ArithmeticFusedTerminalCodomainRoom.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation Z:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation N:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation terminal:=ArithmeticFusedReentryCarrier.terminal.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation input s:=(ArithmeticFusedFutureObserverChoice.input (E.origin s) (E.worker s) (E.width s) (E.bound s) (E.price s)).
Definition input_carrier G s:derives G (Le (input s) (Z s)).
Proof. apply ArithmeticFusedReentryCarrier.input. Defined.
Definition carrier_terminal G s:derives G (Le (Z s) (terminal (Z s))).
Proof. eapply transitive;[exact (ArithmeticAdditionCancellation.extend_right G (Z s) (Z s))|].
 unfold terminal;ArithmeticFusedZeroSelection.pick. Defined.
Definition width_carrier G s:derives G (Le (E.width s) (Z s)).
Proof. eapply transitive;[|apply input_carrier];unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick. Defined.
Definition worker_carrier G s:derives G (Le (worker_bound (K s)) (Z s)).
Proof.
 pose (h:=ArithmeticFusedFutureObserverChoice.hi (E.worker s) (E.bound s) (E.price s)).
 eapply transitive with (t:=h);[unfold h,ArithmeticFusedFutureObserverChoice.hi;ArithmeticFusedZeroSelection.pick|].
 eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|].
 eapply transitive;[|apply input_carrier];unfold ArithmeticFusedFutureObserverChoice.input,h;ArithmeticFusedZeroSelection.pick.
Defined.
Section Physical.
Context (G:list formula) (s:E.setup) (R T W I:term).
Let x:=Z s. Let J:=N (terminal x) R T W I.
Definition compact_syntax:derives G (Le (syntax_bound (K s)) (syntax_bound J)).
Proof. eapply transitive;[apply ArithmeticFusedCapturedNumerics.syntax_base|].
 eapply transitive;[apply ArithmeticFusedCapturedNumerics.base_carrier|].
 eapply transitive;[apply carrier_terminal|apply ArithmeticTypedModelSyntax.syntax_cover]. Defined.
Definition compact_normal:derives G (Le (normal_bound (K s)) (normal_bound J)).
Proof. eapply transitive;[apply ArithmeticFusedCapturedNumerics.normal_base|].
 eapply transitive;[apply ArithmeticFusedCapturedNumerics.base_carrier|].
 eapply transitive;[apply carrier_terminal|apply ArithmeticTypedModelSyntax.normal_cover]. Defined.
Definition compact_entry:derives G (Le (entry_bound (K s)) (entry_bound J)).
Proof. eapply transitive;[apply ArithmeticFusedCapturedNumerics.entry_base|].
 eapply transitive;[apply ArithmeticFusedCapturedNumerics.base_carrier|].
 eapply transitive;[apply carrier_terminal|apply ArithmeticTypedModelSyntax.entry_cover]. Defined.
Definition compact_worker:derives G (Le (worker_bound (K s)) (worker_bound J)).
Proof. eapply transitive;[apply worker_carrier|apply carrier_terminal]. Defined.
Definition destination f:derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity J f)
 (ArithmeticTypingOffsetParameters.src_bound (E.target s))).
Proof.
 eapply transitive with (t:=ArithmeticFusedReentryCarrier.target x).
 - change (derives G (Le (ArithmeticFusedZeroApplicationClosure.capacity (ArithmeticFusedReentryCarrier.model x))
   (ArithmeticFusedReentryCarrier.target x))).
   unfold ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick.
 - apply ArithmeticFusedFutureObserverChoice.reentry_input.
Defined.
Context (O:parameters) (bound:derives G (Le (ArithmeticFusedZeroSelection.old O) (E.width s))).
Definition origin_normal:derives G (Le (normal_bound O) x).
Proof. eapply transitive;[apply ArithmeticFusedCapturedNumerics.normal_old|].
 eapply transitive;[exact bound|apply width_carrier]. Defined.
Definition origin_syntax:derives G (Le (syntax_bound O) x).
Proof. eapply transitive;[apply ArithmeticFusedCapturedNumerics.syntax_old|].
 eapply transitive;[exact bound|apply width_carrier]. Defined.
Let visible := Add (normal_bound O) (syntax_bound O).
Let visible_bound:derives G (Le visible (Add x x)):=ArithmeticAdditionOrder.monotone _ _ _ _ _ origin_normal origin_syntax.
Definition scope_head:derives G (Le (ArithmeticScopeCarrier.scope_limit visible) (syntax_bound J)).
Proof. eapply transitive;[apply ArithmeticScopeCarrier.field_limit;exact visible_bound|].
 eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold terminal;ArithmeticFusedZeroSelection.pick. Defined.
Definition normal_head:derives G (Le (ArithmeticNormalCallBounds.both_head visible visible) (normal_bound J)).
Proof.
 eapply transitive with (t:=ArithmeticNormalCallBounds.both_head (Add x x) (Add x x)).
 - unfold ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;
   apply ArithmeticAdditionOrder.monotone; repeat first [exact visible_bound|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold terminal;ArithmeticFusedZeroSelection.pick.
Defined.
End Physical.
End ArithmeticFusedTerminalCodomainRoom.
Print Assumptions ArithmeticFusedTerminalCodomainRoom.destination.
Print Assumptions ArithmeticFusedTerminalCodomainRoom.normal_head.
