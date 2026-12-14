(** Recover a Shift in a smaller sufficient model from a larger-model
    observation, by constructive totality and original functionality. The
    output is not assumed bounded in advance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticModelCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftFunctionality.
Module ArithmeticShiftModelRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition recover G B R V T W U n k t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model V T (Succ V))) (MU:derives G (model W U (Succ W)))
 (CV:derives G (Le (ArithmeticShiftEnvelopes.limit B) V)) (CW:derives G (Le V W))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (fact U (Succ W) Shift [k;t;u])) : derives G (fact T (Succ V) Shift [k;t;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT;cbn [rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;cbn [rename_term] in PMU.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite fact_rename in PHF;cbn [map] in PHF.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G B R V T n k t MR MT CV HK HS)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
  assert (HA:derives C (fact (shift_term T) (Succ (shift_term V)) Shift [shift_term k;shift_term t;Var 0])) by
   (eapply and_right;eapply and_right;apply here);
  assert (HE:derives C (Eq (Var 0) (shift_term u))) by
   (eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact PMU|
    eapply ArithmeticModelCarrier.original_fact;[apply under;exact PCW|apply under;exact PMT|apply under;exact PMU|exact HA]|
    apply under;exact PHF])
 end.
 eapply ArithmeticFactTransport.transport;[|exact HA].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]].
Defined.
End ArithmeticShiftModelRecovery.
Print Assumptions ArithmeticShiftModelRecovery.recover.
