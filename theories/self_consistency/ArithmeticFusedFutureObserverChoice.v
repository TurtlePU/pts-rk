(** Allocate the direct typing prefix and its output observer after the
    environment maps and compact worker are known. The observer's original
    and normalized graphs are the actual prefix output graphs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions
 ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix ArithmeticNormalizedProgram ArithmeticStructuralCallBounds ArithmeticNumericEnvelopes ArithmeticNormalCallBounds ArithmeticScopeCarrier
 ArithmeticFusedZeroModelChoice ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureTyping ArithmeticFusedFutureZeroImage ArithmeticFusedReentryCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFutureAnchor ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticScopePolynomialRecovery ArithmeticCheckerProgram ArithmeticTermTowerBounds.
Module ArithmeticFusedFutureObserverChoice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module H:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Module F:=ArithmeticFusedZeroSelection.ArithmeticFusedZeroSelection.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module D:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module O:=ArithmeticFusedFutureCommonObserver.ArithmeticFusedFutureCommonObserver.
Module N:=ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation jr:=rename_parameters.
Local Abbreviation sub:=Q.substitutions.
Definition rep m B:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ Zero;m;m;m;B].
Definition hi W m B:=let K:=C.source W in F.sum [C.destination_bound W;H.completion_bound (C.transport W);syntax_bound K;worker_bound K;normal_bound K;entry_bound K;rep m B].
Definition vis O0:=Add (normal_bound O0) (syntax_bound O0).
Definition input O0 W w m B:=let z:=hi W m B in let v:=vis O0 in F.sum [T.syntax_limit z;T.normal_limit z;w;m;B;ArithmeticNumericEnvelopes.head_limit B;
 ArithmeticScopeCarrier.scope_limit (syntax_bound O0);ArithmeticScopeCarrier.scope_limit v;ArithmeticNormalCallBounds.both_head v v].
Definition context_head w h data:=ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Context [Add w h;data].
Definition scope_head w h data:=ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [Add w h;data].
Definition reentry O0 W w m B h data:=ArithmeticFusedReentryCarrier.numerics O0 W h data (input O0 W w m B).
(** The readback at the end of a graded application path reuses its original reduction count. *)
Definition replay_reserve x:=ArithmeticTermTowerBounds.iterate (552+6) (ArithmeticFusedReentryCarrier.target x).
Definition input_at O0 W w m B h data:=Add (input O0 W w m B)
 (Add (Add (ArithmeticFusedFutureAnchor.floor (context_head w h data)) (ArithmeticScopePolynomialRecovery.capacity (scope_head w h data)))
 (replay_reserve (reentry O0 W w m B h data))).
Definition prefix_at O0 W w m B h raw data R0 A q:=N.selected (input_at O0 W w m B h data) R0 A h raw data q.
Definition prefix O0 W w m B h:=prefix_at O0 W w m B h (H.completion_bound (C.transport W)) (C.scope_bound W).
Definition costs O0 W Q0 J w m B h:=let K:=C.source W in let v:=vis O0 in let P:=sub Q0 in
 And (Le (syntax_bound K) (syntax_bound J)) (And (Le (worker_bound K) (worker_bound J)) (And (Le (normal_bound K) (normal_bound J))
 (And (Le (entry_bound K) (entry_bound J)) (And (Le (C.destination_bound W) (worker_bound J)) (And (Le (H.completion_bound (C.transport W)) (syntax_bound J))
 (And (Le (H.completion_bound (C.transport W)) (D.raw_source_bound P)) (And (Le (C.scope_bound W) (D.source_bound P))
 (And (Le (D.raw_source_bound P) (syntax_bound J)) (And (Le h (D.source_bound P)) (And (Le w (Q.src_bound Q0))
 (And (Le (ArithmeticNumericEnvelopes.head_limit B) (syntax_bound J)) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O0)) (syntax_bound J))
 (And (Le (ArithmeticScopeCarrier.scope_limit v) (syntax_bound J)) (And (Le (ArithmeticNormalCallBounds.both_head v v) (normal_bound J))
 (And (Le (rep m B) (worker_bound J)) (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed Q0;B;B]) (normal_bound J))))))))))))))))).
Definition chosen O0 W Q0 J w m B h:=And (Eq (Q.amount Q0) h) (And (ArithmeticFusedFutureTyping.interpretation Q0 J)
 (And (ArithmeticFusedFutureZeroImage.shared Q0 J) (costs O0 W Q0 J w m B h))).
Lemma rep_ren m B f:rn f (rep m B)=rep (rn f m) (rn f B).
Proof. unfold rep,ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Opaque rep.
Lemma hi_ren W m B f:rn f (hi W m B)=hi (C.rename_parameters f W) (rn f m) (rn f B).
Proof. unfold hi,F.sum;cbn [fold_right rename_term];rewrite rep_ren;reflexivity. Qed.
Lemma vis_ren O0 f:rn f (vis O0)=vis (jr f O0).
Proof. reflexivity. Qed.
Definition in_hi G W m B x (p:F.position x [C.destination_bound W;H.completion_bound (C.transport W);syntax_bound (C.source W);worker_bound (C.source W);
 normal_bound (C.source W);entry_bound (C.source W);rep m B]):derives G (Le x (hi W m B)).
Proof. exact (F.component G _ _ p). Defined.
Local Opaque hi vis T.syntax_limit T.normal_limit ArithmeticNumericEnvelopes.head_limit ArithmeticScopeCarrier.scope_limit ArithmeticNormalCallBounds.both_head.
Lemma input_ren O0 W w m B f:rn f (input O0 W w m B)=input (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B).
Proof. unfold input,F.sum;cbn [fold_right rename_term];rewrite T.syntax_limit_rename,T.normal_limit_rename,hi_ren,
 ArithmeticNumericEnvelopes.head_limit_rename,!ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename,vis_ren;reflexivity. Qed.
Lemma reentry_ren O0 W w m B h data f:rn f (reentry O0 W w m B h data)=reentry
 (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) (rn f data).
Proof. unfold reentry;rewrite ArithmeticFusedReentryCarrier.numerics_ren,input_ren;reflexivity. Qed.
Lemma input_at_ren O0 W w m B h data f:rn f (input_at O0 W w m B h data)=input_at (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) (rn f data).
Proof. unfold input_at,replay_reserve,context_head,scope_head;cbn [rename_term];rewrite input_ren,ArithmeticFusedFutureAnchor.floor_ren,ArithmeticScopePolynomialRecovery.capacity_rename,!ArithmeticCallSyntax.invoke_rename,
 ArithmeticTermTowerBounds.iterate_rename,ArithmeticFusedReentryCarrier.target_ren,reentry_ren;reflexivity. Qed.
Definition context_input G O0 W w m B h data:derives G (Le
 (ArithmeticFusedFutureAnchor.floor (context_head w h data)) (input_at O0 W w m B h data)).
Proof. unfold input_at;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition scope_input G O0 W w m B h data:derives G (Le
 (ArithmeticScopePolynomialRecovery.capacity (scope_head w h data)) (input_at O0 W w m B h data)).
Proof. unfold input_at;eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition replay_input G O0 W w m B h data:derives G (Le
 (replay_reserve (reentry O0 W w m B h data)) (input_at O0 W w m B h data)).
Proof. unfold input_at;eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition reentry_input G O0 W w m B h data:derives G (Le
 (ArithmeticFusedReentryCarrier.target (reentry O0 W w m B h data)) (input_at O0 W w m B h data)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply replay_input]. Defined.
Definition room_at G O0 W w m B h raw data R0 A q (Q0:=prefix_at O0 W w m B h raw data R0 A q) (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q0)):
 derives G (O.room Q0 (hi W m B)).
Proof.
 assert (so:derives G (Le (Q.src_bound Q0) (Q.out_bound Q0))) by (apply ArithmeticTypingOffsetModels.source_target_bound;exact MQ).
 assert (oa:derives G (Le (Q.out_bound Q0) (Q.out_aux_bound Q0))) by (apply ArithmeticTypingOffsetSetup.original_auxiliary_capacity;exact MQ).
 apply and_intro;[eapply transitive;[|exact so]|eapply transitive;[|exact oa];eapply transitive;[|exact so]];match goal with |-derives G (Le ?x _)=>change (derives G (Le x (input_at O0 W w m B h data))) end. all: eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold input;F.pick.
Defined.
Definition read_at G O0 W w m B h raw data R0 A q U I (Q0:=prefix_at O0 W w m B h raw data R0 A q) (b:=hi W m B) (J:=O.observer Q0 b U I)
 (hr:derives G (Le (H.completion_bound (C.transport W)) raw)) (hd:derives G (Le (C.scope_bound W) data))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q0)) (MJ:derives G (conditions J)):derives G (chosen O0 W Q0 J w m B h).
Proof.
 pose (V:=input_at O0 W w m B h data). assert (TV:Q.src_bound Q0=V) by reflexivity.
 pose proof (ArithmeticTypingOffsetModels.source_target_bound _ _ MQ) as VS;pose proof (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ MQ) as VA.
 pose proof (ArithmeticTypingOffsetModels.source_context_bound _ _ MQ) as VC.
 rewrite TV in VS,VC.
 assert (VB:forall x,F.position x [T.syntax_limit b;T.normal_limit b;w;m;B;ArithmeticNumericEnvelopes.head_limit B;ArithmeticScopeCarrier.scope_limit (syntax_bound O0);
 ArithmeticScopeCarrier.scope_limit (vis O0);ArithmeticNormalCallBounds.both_head (vis O0) (vis O0)]->derives G (Le x V)) by (intros x hx;eapply transitive;[exact (F.component G _ _ hx)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (ib:forall x,F.position x [C.destination_bound W;H.completion_bound (C.transport W);syntax_bound (C.source W);worker_bound (C.source W);
 normal_bound (C.source W);entry_bound (C.source W);rep m B]->derives G (Le x b)) by (intros x hx;apply in_hi,hx).
 assert (bs:derives G (Le b (syntax_bound J))) by (eapply transitive;[apply T.syntax_cover|eapply transitive;[|exact VS];apply VB,F.first]).
 assert (ba:derives G (Le b (normal_bound J))) by (eapply transitive;[exact bs|exact VA]).
 assert (be:derives G (Le b (entry_bound J))) by apply T.entry_cover.
 assert (hp:derives G (Le h (D.source_bound (sub Q0)))) by (apply N.depth_cover,reflexive).
 assert (H0:derives G (Le (H.completion_bound (C.transport W)) (D.raw_source_bound (sub Q0)))) by (apply N.raw_cover;exact hr).
 assert (SS:derives G (Le (C.scope_bound W) (D.source_bound (sub Q0)))) by (eapply transitive;[exact hd|apply N.data_input]).
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ MQ) as QS.
 assert (rr:derives G (Le (D.raw_source_bound (sub Q0)) (syntax_bound J))).
 { eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ QS)|eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ QS)|exact (ArithmeticTypingOffsetSetup.substitution_capacity _ _ MQ)]]. }
 assert (ctx:forall x, F.position x [T.syntax_limit b;T.normal_limit b;w;m;B;ArithmeticNumericEnvelopes.head_limit B;ArithmeticScopeCarrier.scope_limit (syntax_bound O0);
 ArithmeticScopeCarrier.scope_limit (vis O0);ArithmeticNormalCallBounds.both_head (vis O0) (vis O0)]->derives G (Le x (Q.context_bound Q0))) by (intros x p;eapply transitive;[apply VB,p|exact VC]).
 assert (ty:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [m;ArithmeticFixedOriginInterpretation.seed Q0;B;B]) (normal_bound J))).
 { eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_head_capacity _ _ MQ)].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [exact (ArithmeticTypedOffsetPrefix.seed_context _ _ MQ)|apply ctx;repeat first [apply F.first|apply F.further]]|]);apply reflexive. }
 assert (both:derives G (O.both Q0 b U I)).
 { apply and_intro;unfold ArithmeticFusedFutureTyping.interpretation,ArithmeticFusedFutureZeroImage.shared;repeat first [exact MQ|exact MJ|apply reflexive|apply and_intro]. }
 unfold chosen;apply and_intro;[apply eq_reflexivity|apply and_intro;[exact (and_left _ _ _ both)|apply and_intro;[exact (and_right _ _ _ both)|]]].
 unfold costs. rewrite TV.
 Local Ltac iw ib := solve [apply ib;repeat first [apply F.first|apply F.further]].
 repeat first [exact hp|exact H0|exact SS|exact rr|exact ty|
  eapply transitive with (t:=b);[iw ib|first [exact bs|exact ba|exact be|apply reflexive]]|
  eapply transitive with (t:=V);[iw VB|first [exact VS|eapply transitive;[exact VS|exact VA]|apply reflexive]]|apply and_intro].
Defined.
Definition room G O0 W w m B h R0 A q:=room_at G O0 W w m B h (H.completion_bound (C.transport W)) (C.scope_bound W) R0 A q.
Definition read G O0 W w m B h R0 A q U I:=read_at G O0 W w m B h (H.completion_bound (C.transport W)) (C.scope_bound W) R0 A q U I (reflexive _ _) (reflexive _ _).
Lemma prefix_at_ren O0 W w m B h raw data R0 A q f:Q.rename_parameters f (prefix_at O0 W w m B h raw data R0 A q)=
 prefix_at (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) (rn f raw) (rn f data) (rn f R0) (rn f A) (fun j=>rn f (q j)).
Proof. unfold prefix_at;rewrite ArithmeticSupportedLiftActions.selected_rename,input_at_ren;reflexivity. Qed.
Lemma prefix_ren O0 W w m B h R0 A q f:Q.rename_parameters f (prefix O0 W w m B h R0 A q)=prefix (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) (rn f R0) (rn f A) (fun j=>rn f (q j)).
Proof. unfold prefix;apply prefix_at_ren. Qed.
Definition with_prefix G O0 W w m B h R0 A q X (P:=prefix O0 W w m B h R0 A q) (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (next:forall J f,mv G J f->forall P0 V,Q.amount P0=rn f h->derives J (chosen (jr f O0) (C.rename_parameters f W) P0 V (rn f w) (rn f m) (rn f B) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (O.construct G P (hi W m B) MP (room G O0 W w m B h R0 A q MP)) as avail.
 eapply eliminate;[|exact avail];pose (f:=fun i:nat=>2+i).
 match goal with |-derives ?J _=>assert (shift:mv G J f) by apply ArithmeticFusedZeroFrameWitnesses.raised end.
 pose proof (shift _ MP) as MM;rewrite ArithmeticTypingOffsetSetup.conditions_rename in MM;unfold P in MM;rewrite prefix_ren in MM.
 match goal with |-derives (?A0::?J0) _=>pose proof (here J0 A0) as V end.
 match type of V with derives ?J _=>change (derives J (conditions (O.observer (Q.rename_parameters f P) (rn f (hi W m B)) (Var 1) (Var 0)))) in V end.
 unfold P in V;rewrite prefix_ren,hi_ren in V.
 pose proof (read _ (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) (rn f R0) (rn f A) (fun j=>rn f (q j)) (Var 1) (Var 0) MM V) as out.
 eapply (next _ f shift);[|exact out];reflexivity.
Defined.
Definition construct G O0 W w m B h X
 (next:forall J f,mv G J f->forall P0 V,Q.amount P0=rn f h->derives J (chosen (jr f O0) (C.rename_parameters f W) P0 V (rn f w) (rn f m) (rn f B) (rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (input_at O0 W w m B h (C.scope_bound W)) h (H.completion_bound (C.transport W)) (C.scope_bound W) X).
 intros J f a R0 A q MQ;rewrite input_at_ren in MQ.
 apply (with_prefix _ (jr f O0) (C.rename_parameters f W) (rn f w) (rn f m) (rn f B) (rn f h) R0 A q _ MQ).
 intros J' g b Q0 V h0 data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next _ (fun j=>g (f j)));[intros Y HY;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply b,a,HY|rewrite <-ArithmeticEquality.rename_term_comp;exact h0|].
 rewrite !ArithmeticEquality.rename_term_comp in data.
 assert (or:jr g (jr f O0)=jr (fun i=>g (f i)) O0) by (unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 assert (wr:C.rename_parameters g (C.rename_parameters f W)=C.rename_parameters (fun i=>g (f i)) W) by (unfold C.rename_parameters;rewrite C.map_parameters_compose;apply C.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp).
 rewrite or,wr in data;exact data.
Defined.
End ArithmeticFusedFutureObserverChoice.
Print Assumptions ArithmeticFusedFutureObserverChoice.read.

Print Assumptions ArithmeticFusedFutureObserverChoice.construct.
