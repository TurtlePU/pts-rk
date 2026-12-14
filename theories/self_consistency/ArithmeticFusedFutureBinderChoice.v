(** Price the shared source and target prefix horizons for the ordinary
    joint binder construction. The compact construction is chosen first,
    so its completion fits in the same raw reserve used by both prefixes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTreeCodes ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticExponentLaws
 ArithmeticNumericEnvelopes ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve ArithmeticJointWorkerHelpers ArithmeticJointWorkerState ArithmeticReplacementCodeBudget ArithmeticFusedReentryCarrier
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureSourceReserve.
Module ArithmeticFusedFutureBinderChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module W:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module N:=ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module H:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module F:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Module O:=ArithmeticFusedFutureCommonObserver.ArithmeticFusedFutureCommonObserver.
Module R:=ArithmeticJointWorkerReserve.ArithmeticJointWorkerReserve.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation reserve:=ArithmeticJointWorkerHelpers.reserve.
Local Abbreviation num:=ArithmeticTreeCodes.numeral.
Local Abbreviation log:=ArithmeticFusedZeroInitialFrame.log_start.
Definition source S:=ArithmeticFusedFutureSourceReserve.bound S.
Definition base:=ArithmeticFusedReentryCarrier.base.
Definition logarithm W0 C D:=F.sum [num 5;W.scope_bound W0;ArithmeticNumericEnvelopes.ambient (log (worker_bound (W.source W0)) C D)].
Definition raw S W0 C D h:=R.helper_limit (base S W0) (logarithm W0 C D) h h.
Definition data W0 C D h:=R.data_limit (logarithm W0 C D) h.
Definition floor G W0 C D:derives G (Le (num 5) (logarithm W0 C D)).
Proof. unfold logarithm;F.pick. Defined.
Definition raw_room G S W0 C D h:derives G (Le (H.completion_bound (W.transport W0)) (raw S W0 C D h)).
Proof. eapply transitive with (t:=base S W0);[unfold base;F.pick|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition data_room G W0 C D h:derives G (Le (W.scope_bound W0) (data W0 C D h)).
Proof. eapply transitive with (t:=logarithm W0 C D);[unfold logarithm;F.pick|].
 unfold data,R.data_limit.
 do 2 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]).
 apply ArithmeticReplacementCodeBudget.input_lower.
Defined.
Definition numerical G S W0 C D h:derives G (ArithmeticJointWorkerState.state (W.source W0) (base S W0) (logarithm W0 C D) h Zero
 (log (worker_bound (W.source W0)) C D) (Add C D)).
Proof. apply ArithmeticFusedZeroInitialFrame.numerical;first [unfold logarithm;F.pick|unfold base;F.pick]. Defined.
Definition pairs G Cs Ct h raw0 data0 X
 (step:forall J f,mv G J f->forall Rs Ns p Rt Nt q,
 derives J (ArithmeticTypingOffsetSetup.conditions (N.selected (rn f Cs) Rs Ns (rn f h) (rn f raw0) (rn f data0) p))->
 derives J (ArithmeticTypingOffsetSetup.conditions (N.selected (rn f Ct) Rt Nt (rn f h) (rn f raw0) (rn f data0) q))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G Cs h raw0 data0 X);intros J f a Rs Ns p MP.
 apply (ArithmeticFusedZeroModelChoice.offset J (rn f Ct) (rn f h) (rn f raw0) (rn f data0));intros J' g b Rt Nt q MQ.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose proof (b _ MP) as MP';rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticSupportedLiftActions.selected_rename,!ArithmeticEquality.rename_term_comp in MP'.
 rewrite !ArithmeticEquality.rename_term_comp in MQ. eapply (step _ (fun j=>g (f j)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ a b));[exact MP'|exact MQ].
Defined.
Definition observer G Q0 price X (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q0)) (cost:derives G (O.room Q0 price))
 (step:forall J f,mv G J f->forall U I,derives J (conditions (O.observer (Q.rename_parameters f Q0) (rn f price) U I))->derives J (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact (O.construct G Q0 price MQ cost)].
 exact (step _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 _ G _) (Var 1) (Var 0) (here _ _)).
Defined.
Record tables:=Tables { srct:term; srcn:term; srcm:nat->term; dstt:term; dstn:term; dstm:nat->term; wrk:term; ent:term }.
Definition source_prefix S W0 C D h a:=N.selected (source S) (srct a) (srcn a) h (raw S W0 C D h) (data W0 C D h) (srcm a).
Definition target_prefix S W0 C D w m B h a:=V.prefix_at S W0 w m B h (raw S W0 C D h) (data W0 C D h) (dstt a) (dstn a) (dstm a).
Definition high S W0 C D w m B h a:=O.observer (target_prefix S W0 C D w m B h a) (V.hi W0 m B) (wrk a) (ent a).
Definition chosen S W0 C D w m B h a:=And (ArithmeticTypingOffsetSetup.conditions (source_prefix S W0 C D h a))
 (V.chosen S W0 (target_prefix S W0 C D w m B h a) (high S W0 C D w m B h a) w m B h).
Lemma source_ren S f:rn f (source S)=source (rename_parameters f S).
Proof. apply ArithmeticFusedFutureSourceReserve.bound_ren. Qed.
Lemma base_ren S W0 f:rn f (base S W0)=base (rename_parameters f S) (W.rename_parameters f W0).
Proof. reflexivity. Qed.
Lemma log_ren W0 C D f:rn f (logarithm W0 C D)=logarithm (W.rename_parameters f W0) (rn f C) (rn f D).
Proof. reflexivity. Qed.
Lemma raw_ren S W0 C D h f:rn f (raw S W0 C D h)=raw (rename_parameters f S) (W.rename_parameters f W0) (rn f C) (rn f D) (rn f h).
Proof. unfold raw;rewrite ArithmeticSupportedLiftActions.helper_limit_rename,base_ren,log_ren;reflexivity. Qed.
Lemma data_ren W0 C D h f:rn f (data W0 C D h)=data (W.rename_parameters f W0) (rn f C) (rn f D) (rn f h).
Proof. unfold data;rewrite ArithmeticSupportedLiftActions.data_limit_rename,log_ren;reflexivity. Qed.
Local Opaque raw data source V.input_at V.hi.
Definition construct G S W0 C D w m B h X
 (step:forall J f,mv G J f->forall a,derives J (chosen (rename_parameters f S) (W.rename_parameters f W0) (rn f C) (rn f D)
 (rn f w) (rn f m) (rn f B) (rn f h) a)->derives J (rename_formula f X)):derives G X.
Proof.
 apply (pairs G (source S) (V.input_at S W0 w m B h (data W0 C D h)) h (raw S W0 C D h) (data W0 C D h) X).
 intros J f n Rs Ns p Rt Nt q MP MQ;rewrite source_ren,raw_ren,data_ren in MP;rewrite V.input_at_ren,raw_ren,!data_ren in MQ.
 pose (S1:=rename_parameters f S);pose (W1:=W.rename_parameters f W0);pose (C1:=rn f C);pose (D1:=rn f D);pose (h1:=rn f h).
 pose (raw1:=raw S1 W1 C1 D1 h1);pose (data1:=data W1 C1 D1 h1).
 pose (Q0:=V.prefix_at S1 W1 (rn f w) (rn f m) (rn f B) h1 raw1 data1 Rt Nt q).
 assert (cost:derives J (O.room Q0 (V.hi W1 (rn f m) (rn f B)))) by (apply V.room_at;exact MQ).
 apply (observer J Q0 _ _ MQ cost);intros J' g qmove U I MJ.
 pose proof (qmove _ MP) as MP';rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticSupportedLiftActions.selected_rename,source_ren,raw_ren,data_ren in MP'.
 pose proof (qmove _ (MQ:derives J (ArithmeticTypingOffsetSetup.conditions Q0))) as MQ';rewrite ArithmeticTypingOffsetSetup.conditions_rename in MQ'.
 unfold Q0 in MQ',MJ;rewrite V.prefix_at_ren in MQ',MJ;unfold raw1,data1 in MQ',MJ;rewrite raw_ren,data_ren in MQ',MJ;rewrite V.hi_ren in MJ.
 pose proof (V.read_at _ (rename_parameters g S1) (W.rename_parameters g W1) (rn g (rn f w)) (rn g (rn f m)) (rn g (rn f B)) (rn g h1)
 _ _ (rn g Rt) (rn g Nt) (fun i=>rn g (q i)) U I (raw_room _ _ _ (rn g C1) (rn g D1) (rn g h1)) (data_room _ _ (rn g C1) (rn g D1) (rn g h1)) MQ' MJ) as HC.
 pose (a:=Tables (rn g Rs) (rn g Ns) (fun i=>rn g (p i)) (rn g Rt) (rn g Nt) (fun i=>rn g (q i)) U I).
 assert (H0:derives J' (chosen (rename_parameters g S1) (W.rename_parameters g W1) (rn g C1) (rn g D1) (rn g (rn f w))
 (rn g (rn f m)) (rn g (rn f B)) (rn g h1) a)) by (apply and_intro;[exact MP'|exact HC]).
 unfold S1,W1,C1,D1,h1 in H0;rewrite !ArithmeticEquality.rename_term_comp in H0.
 assert (sc:rename_parameters g (rename_parameters f S)=rename_parameters (fun i=>g (f i)) S) by (unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 assert (wc:W.rename_parameters g (W.rename_parameters f W0)=W.rename_parameters (fun i=>g (f i)) W0) by (unfold W.rename_parameters;rewrite W.map_parameters_compose;apply W.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 rewrite sc,wc in H0;rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (step _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ n qmove) a H0).
Defined.
End ArithmeticFusedFutureBinderChoice.
Print Assumptions ArithmeticFusedFutureBinderChoice.numerical.
Print Assumptions ArithmeticFusedFutureBinderChoice.pairs.

Print Assumptions ArithmeticFusedFutureBinderChoice.construct.
