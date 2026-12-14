(** Only the numerical decoration and its head flag vary from one history
    entry to the next. Both witnesses lie inside the fixed rank carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticRankedRedexProgram ArithmeticRankedLabelCeiling ArithmeticGuardedStampProgram ArithmeticTypingOffsetParameters ArithmeticUniformStampObservers ArithmeticTypedContractumDeclarations ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedUniformStampStore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation sf:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation upF:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation guard:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation all:=ArithmeticTypedContractumDeclarations.all.
Local Abbreviation size:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation ceiling:=ArithmeticUniformStampObservers.ceiling_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Definition entry Z V C A B H S Q F w k n D t g l h:=And (mark Z V k n t l g h) (And (act C A B t l) (And (guard H S n t l) (all F w n D t l S Q))).
Definition packed Z V C A B H S Q F w k n D t g:=exists_block 2 V (entry (up 2 Z) (up 2 V) (up 2 C) (up 2 A) (up 2 B) (up 2 H) (up 2 S) (up 2 Q) (upF 2 F) (up 2 w) (up 2 k) (up 2 n) (up 2 D) (up 2 t) (up 2 g) (Var 1) (Var 0)).
Definition stored (p:fs) F w k n D t g:=packed (p 4) (size p) (p 5) (ceiling p) (p 0) (p 10) (guards p) (p 9) F w k n D t g.
Lemma entry_ren Z V C A B H S Q F w k n D t g l h f:rename_formula f (entry Z V C A B H S Q F w k n D t g l h)=entry (rn f Z) (rn f V) (rn f C) (rn f A) (rn f B) (rn f H) (rn f S) (rn f Q) (rf f F) (rn f w) (rn f k) (rn f n) (rn f D) (rn f t) (rn f g) (rn f l) (rn f h).
Proof. unfold entry;cbn [rename_formula];rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticRankedLabelCeiling.actual_rename,ArithmeticGuardedStampProgram.guarded_rename,ArithmeticTypedContractumDeclarations.all_ren;reflexivity. Qed.
Lemma entry_sub Z V C A B H S Q F w k n D t g l h f:subst_formula f (entry Z V C A B H S Q F w k n D t g l h)=entry (st f Z) (st f V) (st f C) (st f A) (st f B) (st f H) (st f S) (st f Q) (sf f F) (st f w) (st f k) (st f n) (st f D) (st f t) (st f g) (st f l) (st f h).
Proof. unfold entry;cbn [subst_formula];rewrite ArithmeticRankedRedexProgram.fact_subst,ArithmeticRankedLabelCeiling.actual_subst,ArithmeticGuardedStampProgram.guarded_subst,ArithmeticTypedContractumDeclarations.all_sub;reflexivity. Qed.
Lemma stored_ren p F w k n D t g f:rename_formula f (stored p F w k n D t g)=stored (ren f p) (rf f F) (rn f w) (rn f k) (rn f n) (rn f D) (rn f t) (rn f g).
Proof. unfold stored,packed;rewrite block_rename,entry_ren,!up_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,ArithmeticUniformStampObservers.rank_ren,ArithmeticUniformStampObservers.ceil_ren,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Lemma stored_bounded p F w k n D t g:bounded (stored p F w k n D t g).
Proof. apply exists_bounded;unfold entry;apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticTypedContractumDeclarations.all_bounded]]]. Qed.
Definition pack G p F w k n D t g l h (RK:derives G (ArithmeticUniformStampObservers.row p k n t l g h)) (P:derives G (all F w n D t l (guards p) (p 9))):derives G (stored p F w k n D t g).
Proof.
 pose proof (and_left _ _ _ RK) as m;pose (a:=fun i=>nth i [h;l] Zero);eapply (ArithmeticWitnessAssignments.witnesses G 2 (size p) _ a).
 - intros [|[|i]] z;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G (p 4) (Succ(size p)) Context [k;n;t;l;g;h] 3 m)|exact (ArithmeticCheckerFacts.field_bound G (p 4) (Succ(size p)) Context [k;n;t;l;g;h] 5 m)].
 - rewrite entry_sub,!assign_up,ArithmeticTypingOffsetParameters.parameters_assign;apply and_intro;[exact m|apply and_intro;[eapply and_left;eapply and_right;exact RK|apply and_intro;[do 2 eapply and_right;exact RK|exact P]]].
Qed.
End ArithmeticTypedUniformStampStore.
Print Assumptions ArithmeticTypedUniformStampStore.pack.
