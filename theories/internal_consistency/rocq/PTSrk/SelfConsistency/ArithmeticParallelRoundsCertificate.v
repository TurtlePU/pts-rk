(** Elementary arithmetic constructs both the shared seven tables and an exact trace of any number of sweeps funded by the supplied tower segment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassExistence
 ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelRoundResources ArithmeticParallelRounds ArithmeticParallelPassData ArithmeticParallelPassBudget
 ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticAdditionCancellation
 ArithmeticScopePolynomialRecovery ArithmeticDigitBounds ArithmeticCallBounds.
Module ArithmeticParallelRoundsCertificate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelPassModels.ArithmeticParallelPassModels
 ArithmeticParallelRoundResources.ArithmeticParallelRoundResources ArithmeticParallelRoundSyntax.ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep.ArithmeticParallelRoundStep.
Local Abbreviation slots:=ArithmeticParallelPassExistence.slots.
Local Abbreviation space:=ArithmeticParallelPassExistence.space.
Definition stored h M b T n x r a c d e f g k:=And (ready M (slots a c d e f g k)) (trace (setup h M b T n (slots a c d e f g k)) x r).
Definition certificate h M b T n x r:=exists_block 7 (space 7 M) (stored (up 7 h) (up 7 M) (up 7 b) (up 7 T) (up 7 n) (up 7 x) (up 7 r)
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6)).
Lemma stored_subst h M b T n x r a c d e f g k s:subst_formula s (stored h M b T n x r a c d e f g k)=stored
 (subst_term s h) (subst_term s M) (subst_term s b) (subst_term s T) (subst_term s n) (subst_term s x) (subst_term s r)
 (subst_term s a) (subst_term s c) (subst_term s d) (subst_term s e) (subst_term s f) (subst_term s g) (subst_term s k).
Proof. unfold stored;cbn [subst_formula];rewrite ArithmeticParallelPassExistence.ready_subst,trace_subst;reflexivity. Qed.
Lemma stored_rename h M b T n x r a c d e f g k s:rename_formula s (stored h M b T n x r a c d e f g k)=stored
 (rename_term s h) (rename_term s M) (rename_term s b) (rename_term s T) (rename_term s n) (rename_term s x) (rename_term s r)
 (rename_term s a) (rename_term s c) (rename_term s d) (rename_term s e) (rename_term s f) (rename_term s g) (rename_term s k).
Proof. unfold stored;cbn [rename_formula];rewrite ready_rename,trace_rename;reflexivity. Qed.
Lemma certificate_rename h M b T n x r s:rename_formula s (certificate h M b T n x r)=certificate
 (rename_term s h) (rename_term s M) (rename_term s b) (rename_term s T) (rename_term s n) (rename_term s x) (rename_term s r).
Proof. unfold certificate;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticParallelPassExistence.space_rename,stored_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G h M b T n x r p (K:forall i,i<7->derives G (Le (p i) (bound i M))) (P:derives G (ready M p)) (H:derives G (trace (setup h M b T n p) x r)):
 derives G (certificate h M b T n x r).
Proof. eapply (ArithmeticWitnessAssignments.witnesses G 7 _ _ p);[intros i I;eapply transitive;[apply K;exact I|apply ArithmeticParallelPassExistence.room;exact I]|].
 rewrite stored_subst,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption. Defined.
Definition scoped_input G h M b T n p x r j w U R (P:derives G (ready M p)) (O:derives G (model U R (Succ U)))
 (F:derives G (ArithmeticTowerSyntax.segment h M b T)) (L:derives G (Le (last j r) h)) (D:derives G (ArithmeticBoundedDigits.digitF T b j w))
 (B:derives G (Le (Add n x) w)) (S:derives G (fact R (Succ U) Scope [n;x])):derives G (input (setup h M b T n p) r j w x).
Proof.
 assert (J:derives G (Le j h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]).
 assert (W:derives G (Le w M)) by (eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact F|exact J]|exact D]).
 apply and_intro;[exact L|apply and_intro;[exact D|apply and_intro;[exact B|]]].
 eapply ArithmeticParallelPassExistence.scoped;[exact O|exact P|eapply transitive;[exact B|exact W]|exact S].
Defined.
Theorem total G h M b T n x r j w U R (O:derives G (model U R (Succ U))) (F:derives G (ArithmeticTowerSyntax.segment h M b T))
 (L:derives G (Le (last j r) h)) (D:derives G (ArithmeticBoundedDigits.digitF T b j w)) (B:derives G (Le (Add n x) w))
 (S:derives G (fact R (Succ U) Scope [n;x])):derives G (certificate h M b T n x r).
Proof.
 apply (all_tables G M);intros J f p m K P;rewrite certificate_rename.
 pose proof (m _ O) as O1;rewrite model_rename in O1;pose proof (m _ F) as F1;rewrite ArithmeticTowerRowSyntax.segment_rename in F1.
 pose proof (m _ D) as D1;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in D1.
 pose proof (m _ S) as S1;rewrite fact_rename in S1.
 pose proof (m _ L) as L1;unfold last in L1;cbn [rename_formula rename_term] in L1;pose proof (m _ B) as B1;cbn [rename_formula rename_term] in B1.
 eapply pack;[exact K|exact P|eapply ArithmeticParallelRounds.run;[exact P|exact F1|eapply scoped_input;[exact P|exact O1|exact F1|exact L1|exact D1|exact B1|exact S1]]].
Qed.
End ArithmeticParallelRoundsCertificate.
Print Assumptions ArithmeticParallelRoundsCertificate.total.
