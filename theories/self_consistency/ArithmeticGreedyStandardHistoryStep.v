From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyStandardAdvance ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistorySyntax ArithmeticAffineIterationEnvelope ArithmeticStandardBoundedPrefix ArithmeticStandardProgram ArithmeticOriginalStepProgram ArithmeticCheckerProgram ArithmeticFusedZeroFrameWitnesses ArithmeticNormalHistorySyntax ArithmeticSuccessorDeductions ArithmeticStandardExtensionBudget ArithmeticCountedModelSyntax ArithmeticStandardChainSyntax ArithmeticClauseRenaming.
Module ArithmeticGreedyStandardHistoryStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticGreedyStandardHistorySyntax.ArithmeticGreedyStandardHistorySyntax.
Local Abbreviation path:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Definition history (p:nat->term):=path (p 6) (p 7) (p 13) (p 14) (p 15) (p 11) (p 12).
Definition step (p:nat->term) s v:=ArithmeticOriginalStepProgram.fact (p 6) (p 7) (p 13) s v.
Lemma history_rename p f:rename_formula f (history p)=history (ren f p). Proof. apply ArithmeticNormalHistorySyntax.history_rename. Qed.
Lemma step_rename p s v f:rename_formula f (step p s v)=step (ren f p) (rename_term f s) (rename_term f v). Proof. apply ArithmeticOriginalStepProgram.fact_rename. Qed.
Record settings G (p:nat->term):Type:=Ready {
 core:ArithmeticGreedyStandardAdvance.frame G p (p 13) (p 14);
 original:derives G (model (p 8) (p 9) (Succ(p 8)));
 input:derives G (ArithmeticOriginalStepProgram.model (p 6) (p 9) (Succ(p 8)) (p 7));
 target:derives G (ArithmeticOriginalStepProgram.model (p 0) (p 1) (Succ(p 0)) (p 10));
 original_room:derives G (Le (p 8) (p 0)); step_room:derives G (Le (p 6) (p 0)); count_room:derives G (Le (cap (p 6) (p 11)) (p 5));
 steps:derives G (history p)}.
Arguments core {G p} _. Arguments original {G p} _. Arguments input {G p} _. Arguments target {G p} _. Arguments original_room {G p} _. Arguments step_room {G p} _. Arguments count_room {G p} _. Arguments steps {G p} _.
Definition lift G p K f (m:mv G K f) (F:settings G p):settings K (ren f p).
Proof. destruct F as [f0 o i t r c b s];constructor;[exact (ArithmeticGreedyStandardAdvance.moved G p _ _ K f m f0)|pose proof (m _ o) as z;rewrite model_rename in z;exact z|pose proof (m _ i) as z;rewrite ArithmeticOriginalStepProgram.model_rename in z;exact z|pose proof (m _ t) as z;rewrite ArithmeticOriginalStepProgram.model_rename in z;exact z|exact (m _ r)|exact (m _ c)|exact (m _ b)|pose proof (m _ s) as z;rewrite history_rename in z;exact z]. Defined.
Definition retarget G p s v k (E:derives G (Eq s v)) (H:derives G (reach p s k)):derives G (reach p v k).
Proof. pose proof (eq_subst G s v (reach (ren S p) (Var 0) (shift_term k))) as P;unfold inst in P;rewrite !reach_subst,!instantiate_shift_term,(reach_ext _ p _ _ (fun j=>instantiate_shift_term s (p j))),(reach_ext _ p _ _ (fun j=>instantiate_shift_term v (p j))) in P;exact (P E H). Defined.
Definition enlarge G p s k l (K:derives G (Le k l)) (H:derives G (reach p s k)):derives G (reach p s l).
Proof. apply and_intro;[eapply and_left;exact H|];eapply ArithmeticStandardBoundedPrefix.enlarge;[eapply ArithmeticAffineIterationEnvelope.monotone;exact K|eapply and_right;exact H]. Defined.
(** One step uses only the checker models and the allowance for the count.
    The actual suffix history is supplied separately by the traversal. *)
Definition funded_step G p s v k j (F:ArithmeticGreedyStandardAdvance.frame G p (p 13) (p 14))
 (MR:derives G (model (p 8) (p 9) (Succ(p 8)))) (MQ:derives G (ArithmeticOriginalStepProgram.model (p 6) (p 9) (Succ(p 8)) (p 7)))
 (MB:derives G (ArithmeticOriginalStepProgram.model (p 0) (p 1) (Succ(p 0)) (p 10)))
 (RW:derives G (Le (p 8) (p 0))) (RV:derives G (Le (p 6) (p 0))) (RC:derives G (Le (cap (p 6) (p 11)) (p 5))) (K:derives G (Le (Succ k) (p 11))) (J:derives G (Le j (cap (p 6) k)))
 (E:derives G (step p s v)) (S0:derives G (fact (p 1) (Succ(p 0)) Scope [p 13;s])) (H:derives G (ArithmeticStandardProgram.fact (p 0) (p 4) (p 13) (p 14) j s)):derives G (reach p v (Succ k)).
Proof.
 pose proof (reflects _ _ _ (field_bound G (p 7) (Succ(p 6)) Context [p 13;s;v] 1 E)) as z.
 pose proof (ArithmeticGreedyStandardCount.growth G (p 6) s j k z J) as bound.
 pose proof (ArithmeticGreedyStandardCount.embed G (p 8) (p 9) (p 6) (p 7) (p 0) (p 1) (p 10) (p 13) s v RW RV MR (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ (ArithmeticGreedyStandardAdvance.models F)) MQ MB E) as e.
 pose proof (ArithmeticGreedyStandardAdvance.advance G p (p 13) (p 14) s v j (p 10) F) as A.
 assert (room:derives G (Le (ArithmeticStandardExtensionBudget.one_step s j) (p 5))) by (eapply transitive;[exact bound|eapply transitive;[eapply ArithmeticAffineIterationEnvelope.monotone;exact K|exact RC]]).
 specialize (A room MB S0 e H);apply and_intro;[eapply and_left;exact A|eapply ArithmeticStandardBoundedPrefix.enlarge;[exact bound|eapply and_right;exact A]].
Defined.
Definition apply_at G p s v k j (F:settings G p) (K:derives G (Le (Succ k) (p 11))) (J:derives G (Le j (cap (p 6) k)))
 (E:derives G (step p s v)) (S0:derives G (fact (p 1) (Succ(p 0)) Scope [p 13;s])) (H:derives G (ArithmeticStandardProgram.fact (p 0) (p 4) (p 13) (p 14) j s)):derives G (reach p v (Succ k)).
Proof. exact (funded_step G p s v k j (core F) (original F) (input F) (target F) (original_room F) (step_room F) (count_room F) K J E S0 H). Defined.
Definition advance G p s v k (F:settings G p) (K:derives G (Le (Succ k) (p 11))) (E:derives G (step p s v)) (H:derives G (reach p s k)):derives G (reach p v (Succ k)).
Proof.
 pose proof (and_right _ _ _ H) as h;unfold ArithmeticStandardBoundedPrefix.result in h.
 eapply ex_elim;[exact h|];unfold shift_formula;rewrite reach_rename.
 match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) S) by (intros X J;apply under,renaming;exact J) end.
 eapply (apply_at _ (ren S p) _ _ _ (Var 0));[exact (lift _ _ _ _ m F)|exact (m _ K)|eapply and_left;apply here|pose proof (m _ E) as e;rewrite step_rename in e;exact e|pose proof (m _ H) as e;rewrite reach_rename in e;eapply and_left;exact e|eapply and_right;apply here].
Defined.
End ArithmeticGreedyStandardHistoryStep.
Print Assumptions ArithmeticGreedyStandardHistoryStep.advance.
