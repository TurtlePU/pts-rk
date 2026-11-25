(** Weakening a substituent any number of times preserves its node and sort
    certificates. Its new code is thus bounded by an elementary expression
    in the original seed and current depth, independently of the raw table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticScopeCarrier ArithmeticShiftScope ArithmeticModelCarrier ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortShift ArithmeticWorkerBodySortSeed ArithmeticWorkerBodyRankOneResult ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSuperdevelopmentSubstitutionArgument.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Abbreviation ceiling:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Definition entry (p:nat->term) n t:=And (fact (p 5) (Succ (p 4)) Scope [n;t])
 (And (ArithmeticWorkerBodySortSupport.fact (p 16) (p 17) (ceiling (p 13)) t) (ArithmeticBoundedTermNodes.entry (p 14) (p 15) (mass (p 13)) t)).
Lemma entry_rename p n t f:rename_formula f (entry p n t)=entry (ren f p) (rename_term f n) (rename_term f t).
Proof. unfold entry;cbn [rename_formula];rewrite fact_rename,ArithmeticWorkerBodySortSupport.fact_rename,ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Lemma entry_subst p n t f:subst_formula f (entry p n t)=entry (sub f p) (subst_term f n) (subst_term f t).
Proof. unfold entry;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerBodySortSupport.fact_subst,ArithmeticBoundedTermNodes.entry_subst;reflexivity. Qed.
Lemma entry_bounded p n t:bounded (entry p n t).
Proof. unfold entry;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply ArithmeticWorkerBodySortSupport.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded]]. Qed.
Definition sc (p:nat->term) n t:=fact (p 5) (Succ (p 4)) Scope [n;t].
Definition shifted (p:nat->term) k t u:=fact (p 7) (Succ (p 6)) Shift [k;t;u].
Definition ready (p:nat->term):=ArithmeticWorkerBodySortCodeSyntax.model (p 4) (p 5) (p 14) (p 15) (p 16) (p 17).
Record settings G (p:nat->term):Type:=Setup {
 models:derives G (ready p); raw:derives G (model (p 6) (p 7) (Succ (p 6)));
 scope_room:derives G (Le (ArithmeticScopeCarrier.scope_limit (Succ (p 6))) (p 4));
 seed_nodes:derives G (Le (ArithmeticTermNodesBounds.limit (p 4)) (p 14));
 shifted_nodes:derives G (Le (ArithmeticTermNodesProgram.query (p 6) (mass (p 13))) (p 14));
 seed_sorts:derives G (Le (ArithmeticWorkerBodySortSupport.query (ceiling (p 13)) (ceiling (p 13))) (p 16));
 shifted_sorts:derives G (Le (ArithmeticWorkerBodySortShift.query (p 6) (ceiling (p 13))) (p 16))}.
Arguments models {G p} _.
Definition seed G p n t (F:settings G p) (S:derives G (sc p n t)) (T:derives G (Le t (p 13))):derives G (entry p n t).
Proof.
 destruct F as [F R sr N nr K kr];apply and_intro;[exact S|apply and_intro].
 - eapply (ArithmeticWorkerBodySortSeed.seed G (p 4) (p 5));[exact (and_left _ _ _ F)|exact (and_right _ _ _ (and_right _ _ _ F))|exact K| |exact S].
   eapply transitive;[apply successor_right;exact T|apply ArithmeticAdditionCancellation.extend_right].
 - eapply (ArithmeticWorkerBodyRankOneResult.input_count G (p 4) (p 5) (p 14) (p 15) n t (mass (p 13)));[exact (and_left _ _ _ F)|exact (and_left _ _ _ (and_right _ _ _ F))|exact N|exact S|].
   eapply transitive;[apply successor_right;exact T|apply ArithmeticWorkerBodyRankOneResult.image_mass].
Defined.
Definition price G p n t (F:settings G p) (E:derives G (entry p n t)) (N:derives G (Le n (p 13))):derives G (Le t (code (p 13))).
Proof. exact (ArithmeticWorkerBodyRankOneResult.price G (p 4) (p 5) (p 14) (p 15) (p 16) (p 17) (p 13) n t (models F) (and_left _ _ _ E) (and_left _ _ _ (and_right _ _ _ E)) (and_right _ _ _ (and_right _ _ _ E)) N). Defined.
Theorem lift G p n k t u (F:settings G p) (E:derives G (entry p n t)) (H:derives G (shifted p k t u)) (N:derives G (Le n (p 6))):derives G (entry p (Succ n) u).
Proof.
 destruct F as [F R sr N0 nr K kr];apply and_intro;[|apply and_intro].
 - eapply (ArithmeticShiftScope.scope_shift _ _ _ n k t u);[exact (and_left _ _ _ F)|exact (and_left _ _ _ E)| |].
   + eapply ArithmeticModelCarrier.original_fact;[eapply ArithmeticCallBounds.forget_successor,ArithmeticScopeCarrier.carrier_bound;exact sr|exact R|exact (and_left _ _ _ F)|exact H].
   + eapply ArithmeticScopeCarrier.head_bound;[exact sr|apply successor_monotone;exact N|apply successor_right,reflects;exact (field_bound G (p 7) (Succ (p 6)) Shift [k;t;u] 2 H)].
 - eapply ArithmeticWorkerBodySortShift.bounded_preserve;[exact R|exact (and_right _ _ _ (and_right _ _ _ F))|exact (and_left _ _ _ (and_right _ _ _ E))|exact H|apply reflexive|exact kr].
 - eapply ArithmeticBoundedTermNodes.shift;[exact R|exact (and_left _ _ _ (and_right _ _ _ F))|exact nr|exact H|exact (and_right _ _ _ (and_right _ _ _ E))].
Qed.
End ArithmeticSuperdevelopmentSubstitutionArgument.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionArgument.price.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionArgument.lift.
