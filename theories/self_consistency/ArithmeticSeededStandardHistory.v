(** Append an original contextual suffix to an already counted Standard
    prefix. The prefix's source and the suffix's first term may differ. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyStandardAdvance ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistorySyntax ArithmeticGreedyStandardHistoryStep
 ArithmeticOriginalStepProgram ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalHistorySyntax ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant
 ArithmeticNormalHistoryTraversal ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticFusedZeroFrameWitnesses
 ArithmeticStandardBoundedPrefix ArithmeticDigitSubstitution.
Module ArithmeticSeededStandardHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyStandardHistorySyntax.ArithmeticGreedyStandardHistorySyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Local Abbreviation step:=ArithmeticGreedyStandardHistoryStep.step.
Local Abbreviation path:=ArithmeticNormalHistorySyntax.history.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Record resources G (p:nat->term):Type:=Budget {
 core:ArithmeticGreedyStandardAdvance.frame G p (p 13) (p 14);
 original:derives G (model (p 8) (p 9) (Succ(p 8)));
 input:derives G (ArithmeticOriginalStepProgram.model (p 6) (p 9) (Succ(p 8)) (p 7));
 target:derives G (ArithmeticOriginalStepProgram.model (p 0) (p 1) (Succ(p 0)) (p 10));
 original_room:derives G (Le (p 8) (p 0));step_room:derives G (Le (p 6) (p 0));count_room:derives G (Le (cap (p 6) (p 11)) (p 5))}.
Definition mapped G p J f (m:move G J f) (R:resources G p):resources J (ren f p).
Proof. destruct R as [c o i t bw bv bc];constructor;[exact (ArithmeticGreedyStandardAdvance.moved _ _ _ _ _ _ m c)|carry m o model_rename|
 carry m i ArithmeticOriginalStepProgram.model_rename|carry m t ArithmeticOriginalStepProgram.model_rename|exact (m _ bw)|exact (m _ bv)|exact (m _ bc)]. Defined.
Definition advance G p s v k (R:resources G p) (K:derives G (Le (Succ k) (p 11))) (E:derives G (step p s v)) (H:derives G (reach p s k)):derives G (reach p v (Succ k)).
Proof.
 pose proof (and_right _ _ _ H) as h;unfold ArithmeticStandardBoundedPrefix.result in h.
 eapply ex_elim;[exact h|];unfold shift_formula;rewrite reach_rename.
 match goal with |-derives (?A::?C) _=>assert (m:move G (A::C) S) by (intros X J;apply under,renaming;exact J) end.
 destruct (mapped _ _ _ _ m R) as [c o i t bw bv bc].
 eapply (ArithmeticGreedyStandardHistoryStep.funded_step _ (ren S p) (shift_term s) (shift_term v) (shift_term k) (Var 0));[exact c|exact o|exact i|exact t|exact bw|exact bv|exact bc|exact (m _ K)|
 eapply and_left;apply here|carry m E ArithmeticGreedyStandardHistoryStep.step_rename|pose proof (m _ H) as z;rewrite reach_rename in z;eapply and_left;exact z|eapply and_right;apply here].
Defined.
Definition trace (p:nat->term) y l:=path (p 6) (p 7) (p 13) y (p 15) l (p 12).
Lemma trace_ren p y l f:rename_formula f (trace p y l)=trace (ren f p) (rename_term f y) (rename_term f l).
Proof. apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Definition config (p:nat->term) l:=ArithmeticParallelHistoryInvariantSyntax.Config (p 6) (p 7) (p 13) (p 12) l (p 15) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition finish G p y l (H:derives G (trace p y l)):derives G (level p Zero).
Proof.
 apply build;intros J f m k z B D A;pose (q:=ren f p);pose proof (m _ H) as h;rewrite trace_ren in h.
 pose proof (ArithmeticNormalHistoryTraversal.digit_unique J (q 12) (Succ(q 6)) Zero z (q 15) D (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)) as eq.
 eapply (ArithmeticGreedyStandardHistoryStep.enlarge J q (q 15) k);[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]|
 exact (ArithmeticGreedyStandardHistoryStep.retarget J q _ _ _ eq A)].
Defined.
Definition extend G p y l i (R:resources G p) (H:derives G (trace p y l)) (I:derives G (Le (Succ i) l)) (P:derives G (level p i)):derives G (level p (Succ i)).
Proof.
 apply build;intros J f m k z B D A;pose (q:=ren f p);pose (a:=rename_term f i);pose proof (m _ H) as h;rewrite trace_ren in h.
 assert (EQ:derives J (Eq (Add k (Succ a)) (Add (Succ k) a))) by (eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor]).
 pose proof (ArithmeticOrderDeductions.left_equality _ _ _ _ EQ B) as B1.
 assert (B2:derives J (Le (Succ k) (q 11))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B1]).
 eapply (ArithmeticParallelHistoryInvariant.open_previous J (config q (rename_term f l)) a z);[exact (m _ I)|exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h)|exact D|].
 intros C g w v V E;rewrite goal_rename;pose (r:=ren g q).
 pose proof (w _ (m _ P)) as pp;rewrite !level_rename in pp;pose proof (w _ A) as aa;rewrite reach_rename in aa.
 eapply (use C r _ (Succ (rename_term g k)) v pp);[exact (w _ B1)|exact V|].
 exact (advance C r (rename_term g z) v (rename_term g k) (mapped _ _ _ _ w (mapped _ _ _ _ m R)) (w _ B2) E aa).
Defined.
Definition property p l:=Imp (Le (Var 0) (shift_term l)) (ArithmeticGreedyStandardHistorySyntax.property p).
Lemma at_index p l i:inst i (property p l)=Imp (Le i l) (level p i).
Proof. unfold property,inst;cbn [subst_formula subst_term replace_zero];rewrite instantiate_shift_term;fold (inst i (ArithmeticGreedyStandardHistorySyntax.property p));rewrite inst_property;reflexivity. Qed.
Lemma next_index p l:subst_formula next_subst (property p l)=Imp (Le (Succ(Var 0)) (shift_term l)) (level (ren S p) (Succ(Var 0))).
Proof. unfold property;cbn [subst_formula subst_term next_subst];rewrite next_property,ArithmeticOrderDeductions.next_shift;reflexivity. Qed.
Theorem append G p y l k (R:resources G p) (T:derives G (trace p y l)) (B:derives G (Le (Add k l) (p 11)))
 (Start:derives G (reach p y k)):derives G (goal p).
Proof.
 assert (H:derives G (All (property p l))).
 { apply induct;[apply bounded_imp;[constructor|apply level_bounded]|rewrite at_index;apply imp_intro,under;exact (finish _ _ _ _ T)|].
   rewrite next_index;apply all_intro,imp_intro,imp_intro.
   match goal with |-derives (?A::?F::?C) _=>assert (m:move G (A::F::C) S) by (intros X h;do 2 apply under;apply renaming;exact h) end.
   eapply (extend _ (ren S p) (shift_term y) (shift_term l));[exact (mapped _ _ _ _ m R)|carry m T trace_ren|apply here|].
   eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,here]. }
 pose proof (all_elim _ _ l H) as I;rewrite at_index in I.
 eapply (use G p l k y (imp_elim _ _ _ I (reflexive _ _)));[exact B|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ T)|exact Start].
Qed.
End ArithmeticSeededStandardHistory.
Print Assumptions ArithmeticSeededStandardHistory.append.
