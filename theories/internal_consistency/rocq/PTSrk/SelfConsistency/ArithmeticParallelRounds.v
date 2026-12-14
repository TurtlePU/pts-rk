(** Arbitrarily many passes share a single original pass graph. The object-language induction ranges over the number of sweeps, with the full endpoint and digit history bounded at every stage. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticParallelPassBounds ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticTowerRowSyntax ArithmeticTowerSyntax.
Module ArithmeticParallelRounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelRoundSyntax.ArithmeticParallelRoundSyntax
 ArithmeticParallelRoundStep.ArithmeticParallelRoundStep.
Definition zero_round G P (F:derives G (segment P)):derives G (at_round P Zero).
Proof. pose proof (push 3 (maximum P) G _ F) as F1;unfold raise in F1;rewrite segment_rename in F1.
 unfold at_round;eapply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;eapply initial;[apply under;exact F1|apply here]. Defined.
Definition next_round G h M b T n p r (R:derives G (ready M p)) (F:derives G (segment (setup h M b T n p)))
 (I:derives G (at_round (setup h M b T n p) r)):derives G (at_round (setup h M b T n p) (Succ r)).
Proof.
 pose proof (push 3 M G _ R) as R1;unfold raise in R1;rewrite ready_rename in R1.
 pose proof (push 3 M G _ F) as F1;unfold raise in F1;rewrite segment_rename in F1.
 pose proof (push 3 M G _ I) as I1;unfold raise in I1;rewrite at_round_rename in I1.
 unfold at_round;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;apply (successor _ (up 3 h) (up 3 M) (up 3 b) (up 3 T) (up 3 n) (acted (fun j=>3+j) p) (Var 2) (Var 1) (Var 0) (up 3 r));[apply under;exact R1|apply under;exact F1|apply under;exact I1|apply here].
Defined.
Definition all_rounds G h M b T n p (R:derives G (ready M p)) (F:derives G (segment (setup h M b T n p))):derives G (All (property (setup h M b T n p))).
Proof.
 apply induct;[apply property_bounded|rewrite property_inst;apply zero_round;exact F|].
 pose proof (renaming _ _ Datatypes.S R) as R1;rewrite ready_rename in R1.
 pose proof (renaming _ _ Datatypes.S F) as F1;rewrite segment_rename in F1.
 apply all_intro,imp_intro;rewrite property_next;apply (next_round _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (acted Datatypes.S p) (Var 0));[apply under;exact R1|apply under;exact F1|apply here].
Defined.
Theorem run G h M b T n p r j w x (R:derives G (ready M p)) (F:derives G (segment (setup h M b T n p)))
 (H:derives G (input (setup h M b T n p) r j w x)):derives G (trace (setup h M b T n p) x r).
Proof. pose proof (all_elim _ _ r (all_rounds G h M b T n p R F)) as I;rewrite property_inst in I.
 exact (apply_round _ _ _ _ _ _ I H (bounded_fields _ _ _ _ _ _ F H)). Qed.
End ArithmeticParallelRounds.
Print Assumptions ArithmeticParallelRounds.all_rounds.
Print Assumptions ArithmeticParallelRounds.run.
