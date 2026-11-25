(** Recover a physically lifted entry for a shorter-horizon compact
    recursion. Its lookup, replacement, classifier, width and future
    typing refer to the same pair of original environment witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticStructuralCallBounds ArithmeticLookupScope
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFacts ArithmeticEnvironmentLookupReconstruction ArithmeticWorkerBodyRankOneOrigin ArithmeticFusedRankOneReplaceBound
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticSupportedLiftNumerics
 ArithmeticPrefixTypingSupport ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedEnvironmentInterpretation ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointApplicationBounds ArithmeticBinderPrefixes ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureAnchor ArithmeticFusedFutureStored ArithmeticFusedFutureSourceObserver
 ArithmeticFusedFutureSupportedValue ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureTyping ArithmeticFusedFutureCommonObserver ArithmeticScopePolynomialRecovery ArithmeticNormalizedProgram.
Module ArithmeticFusedFutureFrameEntry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module A:=ArithmeticFusedFutureFrameAnchor.ArithmeticFusedFutureFrameAnchor.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module S:=ArithmeticFusedFutureSourceObserver.ArithmeticFusedFutureSourceObserver.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module T:=ArithmeticFusedFutureTyping.ArithmeticFusedFutureTyping.
Module H:=ArithmeticFusedFutureLiftedReplay.ArithmeticFusedFutureLiftedReplay.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation wf ctx C n D:=(fact ctx (Succ C) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation scoped:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation shr:=ArithmeticTypingOffsetReamount.at_amount.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Local Ltac pair:=apply ArithmeticStructuralCallBounds.pair_monotone.
Definition paid G O N K m k C n Z i A u V (H0:derives G (H.input O N K m k C n Z)) (lk:derives G (lookup O C i A))
 (hu:derives G (get N Z i u)) (hv:derives G (replaced N one n Z A V)):
 derives G (And (Le u (ArithmeticFusedEnvironmentWidth.limit m)) (Le V (ArithmeticFusedEnvironmentWidth.limit m))).
Proof. pose proof (and_left _ _ _ (and_left _ _ _ H0)) as mn. assert (mo:derives G (conditions O)) by (field H0).
 pose proof (ArithmeticHereditaryNormal.replace_normal _ N one n Z A V mn hv ltac:(field H0)) as nf.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped _ N n V mn (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [one;n;Z;A;V] 1 hv)
 (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [one;n;Z;A;V] 4 hv) nf) as scopeV.
 pose proof (ArithmeticLookupScope.scope_lookup _ (syntax_bound O) (syntax_bound N) (syntax_table O) (syntax_table N) k C i A ltac:(field H0) (original_model _ _ mo) (original_model _ _ mn) ltac:(field H0) lk) as scopeA.
 apply and_intro;[eapply transitive;[eapply transitive with (t:=Z);[apply ArithmeticCallBounds.forget_successor;eapply ArithmeticEnvironmentLookupReconstruction.value_bound;[exact (worker_model _ _ mn)|exact hu]|field H0]|apply ArithmeticAdditionCancellation.extend_right]|].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply (ArithmeticFusedRankOneReplaceBound.bound _ (syntax_bound N) (syntax_table N) (worker_bound N) (worker_table N) m n k Z A V).
 unfold ArithmeticFusedRankOneReplaceBound.input;do 7 (apply and_intro;[first [exact (original_model _ _ mn)|exact (worker_model _ _ mn)|exact scopeA|exact scopeV|field H0]|]).
 apply and_intro;[eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Lookup [C;i;A] 2 lk)|field H0]|exact hv].
Defined.
Definition all_depth G P J n l X u v (eq:derives G (Eq n l)) (M:derives G (T.all_prefixes P J n X u v)):derives G (T.all_prefixes P J l X u v).
Proof. pose proof (eq_subst G n l (T.all_prefixes (Q.rename_parameters Datatypes.S P) (rename_parameters Datatypes.S J) (Var 0) (shift_term X) (shift_term u) (shift_term v))) as K.
 unfold inst in K;rewrite !T.all_sub,!Q.parameters_inst,!parameters_inst,!instantiate_shift_term in K;exact (K eq M).
Defined.
Section Frame.
Variables (G:list formula) (O N:parameters) (W:ArithmeticWorkerConstructionSetup.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (a:B.tables) (C0 D0 w m z h:term).
Variables (R Nc Rw Iw:term) (q:nat->term).
Let Cs:=B.source O.
Let V0:=S.prefix Cs h R Nc q.
Let J0:=ArithmeticFusedFutureCommonObserver.observer V0 Zero Rw Iw.
Let SP:=B.source_prefix O W C0 D0 h a.
Let P:=B.target_prefix O W C0 D0 w m z h a.
Let J:=B.high O W C0 D0 w m z h a.
Let amount:=B.data W C0 D0 h.
Variables (step cost logging k0 n0 d k C n D Z e I i A0 L:term).
Let local:=F.Parameters W maps (shr P e I) J0 J m (ArithmeticFusedEnvironmentWidth.limit m) k C n D Z.
Variables (selected:derives G (B.chosen O W C0 D0 w m z h a))
 (source:derives G (ArithmeticTypingOffsetSetup.conditions V0)) (observer:derives G (conditions J0))
 (frame:derives G (ArithmeticJointFrameSyntax.frame SP P N (B.base O W) (B.logarithm W C0 D0) h step logging cost k0 C0 n0 D0 d k C n D)).
Let mp:=and_left _ _ _ selected.
Let intp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ selected)).
Let mq:=and_left _ _ _ intp.
Let prefix:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame))).
Variables (root:derives G (wf Nc Cs k0 C0)) (current:derives G (wf Nc Cs k C)) (small:derives G (Le n0 w)) (space:derives G (Le (Add d e) h))
 (target:derives G (fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n0;D0])).
Let c:=V.context_head w h amount.
Let s:=V.scope_head w h amount.
Definition support_start u v (hu:derives G (Le u (worker_bound N))) (hv:derives G (Le v (worker_bound N))):
 derives G (ArithmeticFusedFutureSupportedValue.start P J n0 D0 d D e c s u v).
Proof. assert (depthb:derives G (Le (Add n0 d) (Add w h))) by (eapply A.depth_bound;[exact frame|exact small]).
 assert (worker:derives G (Le (worker_bound N) amount)) by (eapply A.worker_bound;exact frame).
 assert (scope:forall t,derives G (Le t (worker_bound N))->derives G (Le (invoke Scope [Add n0 d;t]) s)).
 { intros t bt;pair;[apply reflexive|pair;[exact depthb|pair;[exact (transitive _ _ _ _ bt worker)|apply reflexive]]]. }
 unfold ArithmeticFusedFutureSupportedValue.start;apply and_intro;[|apply and_intro;[exact intp|apply and_intro;[exact (A.scope_floor _ _ _ _ _ _ _ _ _ _ selected)|apply and_intro;[exact (scope u hu)|exact (scope v hv)]]]].
 unfold ArithmeticFusedFutureAnchor.start;apply and_intro;[exact mq|apply and_intro;[field prefix|apply and_intro;[exact target|apply and_intro;[exact space|apply and_intro;[|exact (A.context_floor _ _ _ _ _ _ _ _ _ _ selected)]]]]].
 pair;[apply reflexive|pair;[exact depthb|pair;[eapply transitive;[field frame|eapply A.data_bound;exact frame]|apply reflexive]]].
Defined.
Definition witness u v (input:derives G (H.input J0 N (src W) m k C n Z)) (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup J0 C i A0))
 (point:derives G (ArithmeticSupportedEnvironmentSyntax.value SP P N L one k0 C0 n0 D0 d n D Z i A0 u v)):
 derives G (F.witness local i A0).
Proof.
 assert (hu:derives G (get N Z i u)) by (field point). assert (hv:derives G (replaced N one n Z A0 v)) by (field point).
 pose proof (H.recover _ _ _ _ _ _ _ _ _ _ _ _ _ input bi lk hu hv) as replay.
 pose proof (paid _ _ _ _ _ _ _ _ _ _ _ _ _ input lk hu hv) as width.
 assert (eq:derives G (Eq n (Add n0 d))) by (field prefix). assert (ek:derives G (Eq k (Add k0 d))) by (field prefix).
 pose proof (ArithmeticFusedFutureSupportedValue.all _ P J n0 D0 d D n e c s u v I L (support_start u v
 (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.EnvGet [Z;i;u] 2 hu)
 (ArithmeticJointApplicationBounds.worker_field _ N ArithmeticHereditaryProgram.Replace [one;n;Z;A0;v] 4 hv)) eq ltac:(field point)) as supported.
 eapply (F.introduce_value _ local i A0 u v);[field width|field width|]. unfold F.value;apply and_intro;[field replay|apply and_intro;[field replay|apply and_intro]].
 - apply imp_intro;eapply ArithmeticSupportedEnvironmentInterpretation.class_depth;[apply under,symmetry;exact ek|].
   eapply (S.classify _ Cs h R Nc (B.srct a) (B.srcn a) (B.raw O W C0 D0 h) amount q (B.srcm a) Rw Iw);
   [apply under;exact source|apply under;exact mp|apply under;exact observer|apply under;exact root|apply under;eapply ArithmeticBinderPrefixes.first;[exact ek|exact current]|
   apply under;field prefix|apply under;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact space]|eapply imp_elim;[apply under;field point|apply here]].
 - apply and_intro;[eapply ArithmeticBinderPrefixes.first;[apply symmetry;exact eq|field supported]|apply and_intro].
   + eapply ArithmeticBinderPrefixes.first;[apply symmetry;exact eq|field supported].
   + eapply all_depth;[apply symmetry;exact eq|field supported].
Defined.
End Frame.
End ArithmeticFusedFutureFrameEntry.
Print Assumptions ArithmeticFusedFutureFrameEntry.witness.
