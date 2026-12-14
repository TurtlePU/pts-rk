(** The joint binder invariant pays the rebase and scope-recovery costs
    for every actual target frame from the one original model selection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds
 ArithmeticScopePolynomialRecovery ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureAnchor
 ArithmeticFusedFutureRebase ArithmeticBinderPrefixes ArithmeticSupportedLiftNumerics ArithmeticOffsetSubstitutionSetup ArithmeticNormalizedProgram.
Module ArithmeticFusedFutureFrameAnchor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module S:=ArithmeticJointWorkerState.ArithmeticJointWorkerState.
Local Abbreviation ctx Q n X:=(fact (P.scope_table Q) (Succ (P.scope_bound Q)) Context [n;X]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].
Local Ltac pair:=apply ArithmeticStructuralCallBounds.pair_monotone.
Section Frame.
Context (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (a:B.tables) (C0 D0 w m z h:term).
Let data:=B.data W C0 D0 h.
Let SP:=B.source_prefix O W C0 D0 h a.
Let Q:=B.target_prefix O W C0 D0 w m z h a.
Let base:=B.base O W.
Let price:=B.logarithm W C0 D0.
Variables (chosen:derives G (B.chosen O W C0 D0 w m z h a)).
Let mq:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen))).
Definition context_floor:derives G (Le (ArithmeticFusedFutureAnchor.floor (V.context_head w h data)) (P.scope_bound Q)).
Proof. eapply transitive;[apply V.context_input|exact (ArithmeticTypingOffsetModels.source_scope_bound G Q mq)].
Defined.
Definition scope_floor:derives G (Le (ArithmeticScopePolynomialRecovery.capacity (V.scope_head w h data))
 (ArithmeticOffsetSubstitutionSetup.source_bound (P.substitutions Q))).
Proof. eapply transitive;[apply V.scope_input|exact (ArithmeticTypingOffsetModels.source_input_bound G Q mq)].
Defined.
Variables (N:ArithmeticHereditaryNormalSetup.parameters) (i L C k0 n0 d k X n D:term)
 (frame:derives G (ArithmeticJointFrameSyntax.frame SP Q N base price h i L C k0 C0 n0 D0 d k X n D)).
Let state:=and_left _ _ _ frame.
Definition data_bound:derives G (Le C data).
Proof. eapply (ArithmeticJointWorkerReserve.field_limit _ price i h L C);[field state|exact (S.logarithm _ _ _ _ _ _ _ _ state)|exact (S.context _ _ _ _ _ _ _ _ state)]. Defined.
Definition worker_bound:derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound N) data).
Proof. eapply (ArithmeticJointWorkerReserve.field_limit _ price i h L _);[field state|exact (S.logarithm _ _ _ _ _ _ _ _ state)|exact (S.worker _ _ _ _ _ _ _ _ state)]. Defined.
Definition depth_bound (small:derives G (Le n0 w)):derives G (Le (Add n0 d) (Add w h)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact small|eapply transitive;[field frame|field state]]. Defined.
Definition anchor e (small:derives G (Le n0 w)) (space:derives G (Le (Add d e) h)) (root:derives G (ctx Q n0 D0)):
 derives G (ArithmeticFusedFutureRebase.anchor Q n0 D0 d D e).
Proof.
 eapply (ArithmeticFusedFutureAnchor.construct _ Q n0 D0 d D e (V.context_head w h data));unfold ArithmeticFusedFutureAnchor.start.
 apply and_intro;[exact mq|apply and_intro;[|apply and_intro;[exact root|apply and_intro;[exact space|apply and_intro;[|exact context_floor]]]]].
 - pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix;field prefix.
 - pair;[apply reflexive|pair;[exact (depth_bound small)|pair;[eapply transitive;[field frame|exact data_bound]|apply reflexive]]].
Defined.
Definition scope value U R (small:derives G (Le n0 w)) (bv:derives G (Le value (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (M:derives G (model U R (Succ U))) (V0:derives G (fact R (Succ U) Scope [Add n0 d;value])):
 derives G (ArithmeticTypingOffsetOrigin.type_scope Q (Add n0 d) value).
Proof. eapply (ArithmeticScopePolynomialRecovery.recover _ U R _ _ (V.scope_head w h data));[exact M|exact (ArithmeticTypingOffsetModels.input_original _ _ mq)|exact scope_floor|exact V0|].
 pair;[apply reflexive|pair;[exact (depth_bound small)|pair;[exact (transitive _ _ _ _ bv worker_bound)|apply reflexive]]].
Defined.
End Frame.
End ArithmeticFusedFutureFrameAnchor.
Print Assumptions ArithmeticFusedFutureFrameAnchor.anchor.
Print Assumptions ArithmeticFusedFutureFrameAnchor.scope.
