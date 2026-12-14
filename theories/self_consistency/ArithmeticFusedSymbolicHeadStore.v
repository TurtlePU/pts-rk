(** A common finite observer for all residuals over bounded original
    head-path terms. Restriction of a superdevelopment bounds its output
    before recovery of the surviving weak step and its original script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticCallSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroSelection ArithmeticDomainSyntax
 ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentComparisonTables ArithmeticSuperdevelopmentSubstitutionScope
 ArithmeticWeakTargetModelRecovery ArithmeticTypedSourceSuperReplayHeight ArithmeticProjectedRawInput ArithmeticScopeModelRecovery ArithmeticScopeCarrier
 ArithmeticSubstitutionModelRecovery ArithmeticShapeModelRecovery ArithmeticFusedSymbolicTypedClassifier.
Module ArithmeticFusedSymbolicHeadStore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation supr V R W H:=(ArithmeticSuperdevelopment.model V R (Succ W)H).
Local Abbreviation norm N R W T:=(ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)). Local Abbreviation weak:=ArithmeticWeakTargetModelRecovery.weak.
Local Abbreviation graph:=ArithmeticWorkerBodyParallelProgram.pass. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation scope A:=(ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ A))).
Local Abbreviation query_cap A D:=(query ArithmeticNormalizedProgram.WeakTarget [A;A;D;A]).
Local Abbreviation rawcap:=ArithmeticSubstitutionModelRecovery.size. Local Abbreviation shapecap:=ArithmeticShapeModelRecovery.limit.
Definition prices b V W N:=And (Le (it 299 b)V)(And (Le (it 232 b)W)(And (Le (scope(Add b V))W)
 (And (Le (rawcap(Add b V))W)(And (Le (shapecap b)N)(Le (query_cap(Add b V)b)N))))).
Lemma prices_ren b V W N f:rename_formula f (prices b V W N)=prices (rn f b)(rn f V)(rn f W)(rn f N).
Proof. unfold prices;cbn [rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename,ArithmeticScopeModelRecovery.capacity_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticShapeModelRecovery.limit_rename;unfold query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition V0 b:=it 299 b.
Definition W0 b:=sum [it 232 b;scope(Add b (V0 b));rawcap(Add b (V0 b))].
Definition N0 b:=sum [shapecap b;query_cap(Add b (V0 b))b].
Definition budget G b:derives G (prices b (V0 b)(W0 b)(N0 b)).
Proof. unfold prices;repeat apply and_intro;first [apply reflexive|unfold W0;ArithmeticFusedZeroSelection.pick|unfold N0;ArithmeticFusedZeroSelection.pick]. Qed.
Definition slots (V W N R H T:term) (i:nat):=match i with 0=>V|1=>W|2=>N|3=>R|4=>H|_=>T end.
Definition ren f (p:fs) i:=rn f(p i).
Definition ready b (p:fs):=And (mod(p 1)(p 3))(And (supr (p 0)(p 3)(p 1)(p 4))(And (norm (p 2)(p 3)(p 1)(p 5))(prices b (p 0)(p 1)(p 2)))).
Lemma ready_ren b p f:rename_formula f (ready b p)=ready (rn f b)(ren f p).
Proof. unfold ready;cbn [rename_formula];rewrite model_rename,ArithmeticSuperdevelopment.model_rename,ArithmeticNormalizedFacts.model_rename,prices_ren;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition fresh G b Z (go:forall J f p,ext G J f->derives J (ready (rn f b)p)->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (V:=V0 b);pose (W:=W0 b);pose (N:=N0 b).
 eapply (ArithmeticSuperdevelopmentComparisonTables.original_table G W);intros J f R m mr.
 eapply (ArithmeticSuperdevelopmentComparisonTables.super_table J (rn f V) R (Succ(rn f W)));intros K h H mh ms.
 eapply (ArithmeticFusedSymbolicTypedClassifier.norm K (rn h(rn f W))(rn h R)(rn h(rn f N)));intros A g T mg mt.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;pose (fh:=fun i=>h(f i));pose (fhg:=fun i=>g(h(f i))).
 pose (move:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) mg).
 pose proof (mg _ (mh _ mr)) as mw;rewrite !model_rename in mw;cbn [rename_term] in mw;repeat rewrite rename_term_comp in mw.
 pose proof (mg _ ms) as ms0;rewrite ArithmeticSuperdevelopment.model_rename in ms0;cbn [rename_term] in ms0;repeat rewrite rename_term_comp in ms0.
 repeat rewrite rename_term_comp in mt;pose proof (move _ (budget G b)) as pay;rewrite prices_ren in pay.
 apply (go A fhg (slots (rn fhg V)(rn fhg W)(rn fhg N)(rn (fun i=>g(h i))R)(rn g H)T) move).
 apply and_intro;[exact mw|apply and_intro;[exact ms0|apply and_intro;[exact mt|exact pay]]].
Defined.
Definition step (p:fs)n t u:=graph (p 0)(p 4)n t u.
Definition action (p:fs)n x c y:=weak (p 2)(p 5)n x c y.
Definition restrict G b p V W R H n t u (M:derives G (ready b p))(mr:derives G (mod W R))(mh:derives G (supr V R W H))
 (data:derives G (Le(Add n t)b))(st:sc G n t)(e:derives G (graph V H n t u)):derives G (step p n t u).
Proof.
 destruct st as [A [F [mf sc0]]];pose (pay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 eapply (ArithmeticTypedSourceSuperReplayHeight.restrict G V W R H (p 0)(p 1)(p 3)(p 4)A F b n t u);[exact mr|exact mh|field M|field M|field pay|field pay|exact mf|exact data|exact sc0|exact e].
Defined.
Definition field_bound G p n t u (e:derives G (step p n t u)):derives G (Le u (p 0)).
Proof. pose (q:=fun i:nat=>match i with 0=>p 0|_=>p 4 end);exact (ArithmeticSuperdevelopmentSubstitutionScope.field G q n t u 2 e). Defined.
Definition recover G b p W R V T n x c y (M:derives G (ready b p))(mr:derives G (mod W R))(mt:derives G (norm V R W T))
 (sd:derives G (Le n b))(sx:derives G (Le x (p 0)))(script:derives G (Le c b))(sy:derives G (Le y (p 0)))(e:derives G (weak V T n x c y)):
 derives G (action p n x c y).
Proof.
 pose (A:=Add b (p 0));pose (pay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 eapply (ArithmeticWeakTargetModelRecovery.recover G W R V T (p 1)(p 3)(p 2)(p 5) A b n x c y);[|exact e|].
 - unfold ArithmeticWeakTargetModelRecovery.models;repeat first [exact mr|exact mt|field M|field pay|apply and_intro].
 - apply and_intro;[eapply transitive;[exact sd|apply ArithmeticAdditionCancellation.extend_right]|apply and_intro;[eapply transitive;[exact sx|apply ArithmeticDigitBounds.extend_left]|apply and_intro;[exact script|eapply transitive;[exact sy|apply ArithmeticDigitBounds.extend_left]]]].
Qed.
End ArithmeticFusedSymbolicHeadStore.
Print Assumptions ArithmeticFusedSymbolicHeadStore.fresh.
Print Assumptions ArithmeticFusedSymbolicHeadStore.restrict.
Print Assumptions ArithmeticFusedSymbolicHeadStore.recover.
