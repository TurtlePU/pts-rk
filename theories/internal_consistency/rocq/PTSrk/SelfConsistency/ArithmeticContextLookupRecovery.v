(** Recover an earlier lookup from a later-model observation. Construct its
    earlier witness from original Context scope, then use actual uniqueness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticLookupFunctionality ArithmeticFactTransport
 ArithmeticContextLookupModelSyntax ArithmeticContextLookupComplete.
Module ArithmeticContextLookupRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition recover G B R L T W U n D i A
 (MR:derives G (model B R (Succ B))) (MT:derives G (model L T (Succ L)))
 (MU:derives G (model W U (Succ W)))
 (CL:derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit B) L))
 (CW:derives G (Le L W))
 (HC:derives G (fact R (Succ B) Context [n;D]))
 (HI:derives G (Le (Succ i) n))
 (HL:derives G (fact U (Succ W) Lookup [D;i;A])) :
 derives G (fact T (Succ L) Lookup [D;i;A]).
Proof.
 pose proof (renaming _ _ S MT) as PMT;rewrite model_rename in PMT.
 pose proof (renaming _ _ S MU) as PMU;rewrite model_rename in PMU.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW.
 pose proof (renaming _ _ S HL) as PHL;rewrite fact_rename in PHL;cbn [map] in PHL.
 eapply ex_elim;[exact (ArithmeticContextLookupComplete.complete G B R L T n D i MR MT CL HC HI)|].
 unfold shift_formula;rewrite fact_rename;cbn [map].
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticLookupFunctionality.lookup_unique;[apply under;exact PMU| |apply under;exact PHL].
 eapply ArithmeticModelCarrier.original_fact;
 [apply under;exact PCW|apply under;exact PMT|apply under;exact PMU|eapply and_right;apply here].
Defined.
End ArithmeticContextLookupRecovery.
Print Assumptions ArithmeticContextLookupRecovery.recover.
