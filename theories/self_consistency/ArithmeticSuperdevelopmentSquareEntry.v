(** Localize the incoming body and argument edges of the bounded square in
    two fixed graphs. Reconstruct both original substitutions in the actual
    action checker while keeping their given output codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticFactTransport ArithmeticParallelPassBounds ArithmeticExistingRawSubstitution ArithmeticTypedSourceSuperReplayBeta ArithmeticTypedSourceSuperReplaySupply ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Module ArithmeticSuperdevelopmentSquareEntry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation edge:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge.
Definition width L:=Add (Succ L) L.
Definition room (p:nat->term) L:=And (Le (width L) (p 13)) (And (Le (runs (p 13)) (p 0)) (And (Le (ArithmeticParallelPassBounds.raw (p 13)) (p 12)) (And (Le (runs (p 13)) (p 20)) (Le (ArithmeticParallelPassBounds.raw (p 13)) (p 22))))).
Lemma room_rename p L f:rename_formula f (room p L)=room (ren f p) (rename_term f L).
Proof. unfold room,width;cbn [rename_formula rename_term];rewrite runs_rename,ArithmeticParallelPassBounds.raw_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition body G p L n t u (F:settings G p) (M:derives G (room p L)) (S:derives G (sc p n t)) (T:derives G (Le (Add n t) (p 13))) (E:derives G (target p n t u)):derives G (observed p n t u).
Proof.
 pose proof (source_graph G p F) as g;unfold ArithmeticSuperdevelopmentSubstitutionCases.checked in g;rewrite (ArithmeticSuperdevelopmentSubstitutionActionModels.width G p F) in g.
 pose proof (external_model G p F) as r;rewrite (ArithmeticSuperdevelopmentSubstitutionActionModels.width G p F) in r.
 eapply (ArithmeticTypedSourceSuperReplaySupply.restrict G (p 10) (p 8) (p 9) (p 11) (p 0) (p 12) (p 2) (p 1) (p 4) (p 5) (p 13));[exact (target_raw G p F)|exact (target_graph F)|exact r|exact g|get M|get M|exact (scope_model G p F)|exact T|exact S|exact E].
Defined.
Definition argument G p L n t u (F:settings G p) (M:derives G (room p L)) (S:derives G (sc p n t)) (T:derives G (Le (Add n t) (p 13))) (E:derives G (target p n t u)):derives G (edge p n t u).
Proof.
 pose proof (ArithmeticSuperdevelopmentSubstitutionArgumentAction.weakening (arguments F)) as W.
 eapply (ArithmeticTypedSourceSuperReplaySupply.restrict G (p 10) (p 8) (p 9) (p 11) (p 20) (p 22) (p 23) (p 21) (p 4) (p 5) (p 13));[exact (target_raw G p F)|exact (target_graph F)|exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.raw_model W)|exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.target_graph W)|get M|get M|exact (scope_model G p F)|exact T|exact S|exact E].
Defined.
Definition reflexive_body G p L n t (F:settings G p) (M:derives G (room p L)) (T:derives G (Le (Add n t) (p 13))):derives G (observed p n t t).
Proof.
 pose proof (source_graph G p F) as g;unfold ArithmeticSuperdevelopmentSubstitutionCases.checked in g.
 eapply ArithmeticSuperdevelopment.refl;[exact g|];eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ M))].
 pose proof (transitive _ _ _ _ T (source_region G (p 13))) as a.
 pose proof (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n t) a) as h.
 pose proof (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n t) a) as j.
 eapply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term].
 eapply ArithmeticStructuralCallBounds.pair_monotone;[exact h|];eapply ArithmeticStructuralCallBounds.pair_monotone;[exact j|];eapply ArithmeticStructuralCallBounds.pair_monotone;[exact j|apply reflexive].
Defined.
Definition weaken G p E (F:settings G p):settings (E::G) p.
Proof. eapply (lift G p _ (fun i=>i));[intros Z h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h|intro i;symmetry;apply ArithmeticClauseRenaming.term_identity|exact F]. Defined.
Definition body_option G p L n t u (F:settings G p) (M:derives G (room p L)) (S:derives G (sc p n t)) (T:derives G (Le (Add n t) (p 13))) (E:derives G (optional (p 10) (p 11) n t u)):derives G (observed p n t u).
Proof.
 apply (or_elim _ _ _ _ E).
 - eapply ArithmeticFactTransport.transport;[|apply under;exact (reflexive_body G p L n t F M T)];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply here|exact tt]]].
 - eapply (body _ p L n t u);[apply weaken;exact F|apply under;exact M|apply under;exact S|apply under;exact T|apply here].
Defined.
Definition in_local G p s (S:derives G (Le s (p 13))):derives G (Le s (local_limit p)).
Proof. eapply transitive;[exact S|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]. Defined.
Definition narrow G p n t x a (F:settings G p) (N:derives G (Le (Succ n) (p 13))) (T:derives G (Le t (p 13))) (X:derives G (Le x (p 13)))
 (ST:derives G (sc p (Succ n) t)) (SX:derives G (sc p n x)) (A:derives G (fact (p 9) (Succ (p 8)) Substitute [Zero;x;t;a])):derives G (ArithmeticSuperdevelopmentSubstitutionActionSyntax.raw p Zero x t a).
Proof.
 eapply (ArithmeticTypedSourceSuperReplayBeta.restrict_raw G (p 8) (p 9) (p 6) (p 7));[exact (target_raw G p F)|exact (raw_model G p F)|exact A|].
 eapply (ArithmeticExistingRawSubstitution.construct G (p 18) (p 19) (p 6) (p 7) n);[exact (small G p F)|exact (raw_model G p F)|exact (small_raw G p F)| | |apply ArithmeticOrderDeductions.zero].
 - eapply compact;[exact F|apply in_local;eapply ArithmeticCallBounds.forget_successor;exact N|apply in_local;exact X|exact SX].
 - eapply compact;[exact F|apply in_local;exact N|apply in_local;exact T|exact ST].
Defined.
End ArithmeticSuperdevelopmentSquareEntry.
Print Assumptions ArithmeticSuperdevelopmentSquareEntry.body_option.
Print Assumptions ArithmeticSuperdevelopmentSquareEntry.argument.
Print Assumptions ArithmeticSuperdevelopmentSquareEntry.narrow.
