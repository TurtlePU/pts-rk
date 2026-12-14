(** The induction hypothesis for a literal equality occurrence. The query
    supplies the decoded depth and a digit at the stage of that proof code.
    Its output is one bounded pair of models for all selected endpoints. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require StagePacket.
From ManuscriptSourceCoherence Require UntaggedRows.
From ManuscriptPassSize Require SourceSlots TraceWindow.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticTypedVariable
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticCallBounds ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation st := subst_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation mapped := RoundLogic.mapped.
Definition sites (e : nat -> term) i := nth i [UntaggedRows.width (e 0); e 2; e 3; e 4; e 5; e 6] Zero.
Definition position e c := SourceSlots.source (e 15) (e 10) (Succ c).
Definition limit (e : nat -> term) := Add (e 0) (e 12).
Definition test (e a : nat -> term) c j :=
 And (Eq j (ej (a 0) (a 1) (a 2) (a 3) (a 4))) (And (fact (e 1) (Succ (e 0)) Natural [a 0;a 5])
 (And (Le c (e 8)) (digit (e 14) (e 13) (position e c) (a 6)))).
Definition branch (e a : nat -> term) c j :=
 Imp (test e a c j) (StagePacket.packet (sites e) (a 6) (a 5) (a 2) (a 3)).
Definition task e c j := alls 7 (limit e) (branch (mapped (up 7) e) Var (up 7 c) (up 7 j)).
Definition schema := task (fun i => Var (2+i)) (Var 1) (Var 0).

Lemma pos_sub e c s : st s (position e c) = position (mapped (st s) e) (st s c).
Proof. unfold position, SourceSlots.source, SourceSlots.block, TraceWindow.source_levels.
 cbn [subst_term]; rewrite !ArithmeticCallSyntax.numeral_subst; reflexivity. Qed.
Lemma sites_sub e s i : st s (sites e i) = sites (mapped (st s) e) i.
Proof. destruct i as [|[|[|[|[|[|i]]]]]]; unfold sites; cbn [nth]; try reflexivity; destruct i; reflexivity.
Qed.
Lemma test_sub e a c j s : subst_formula s (test e a c j) =
 test (mapped (st s) e) (mapped (st s) a) (st s c) (st s j).
Proof. unfold test; cbn [subst_formula]; rewrite fact_subst, ArithmeticBoundedDigitSubstitution.bounded_digit_subst, pos_sub.
 unfold ej; rewrite ArithmeticTypedVariable.unary_subst, !ArithmeticCallSyntax.pair_subst; reflexivity. Qed.
Lemma packet_ext e f z n x y (eqn : forall i, e i = f i) :
 StagePacket.packet e z n x y = StagePacket.packet f z n x y.
Proof. unfold StagePacket.packet, RoundLogic.locals.
 apply (f_equal (ArithmeticBoundedQuantifierBlocks.exists_block 4 z)).
 apply RoundLogic.call_ext; intro i; unfold RoundLogic.mapped; rewrite eqn; reflexivity.
Qed.
Local Opaque StagePacket.packet.
Lemma branch_sub e a c j s : subst_formula s (branch e a c j) =
 branch (mapped (st s) e) (mapped (st s) a) (st s c) (st s j).
Proof. unfold branch; cbn [subst_formula]; rewrite test_sub, StagePacket.packet_sub.
 apply (f_equal (Imp _)). apply packet_ext. intro i; apply sites_sub.
Qed.
Lemma task_sub e c j s : subst_formula s (task e c j) =
 task (mapped (st s) e) (st s c) (st s j).
Proof. unfold task. rewrite ArithmeticUniversalBlocks.block_subst, branch_sub,
 !ArithmeticGroundHornSyntax.lifted_up. unfold branch,test,sites,position,limit,RoundLogic.mapped;
 cbn beta; rewrite !ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma at_occurrence e c j : ArithmeticSourcePremiseInduction.result schema e c j = task e c j.
Proof. unfold ArithmeticSourcePremiseInduction.result,schema;rewrite task_sub;reflexivity. Qed.
Lemma small : bounded schema.
Proof. apply alls_bounded, bounded_imp; [|apply StagePacket.small].
 unfold test; repeat first [apply bounded_and|apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|constructor].
Qed.
