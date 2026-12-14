(** Recover the scope of an actual shifted term in a prescribed polynomial
    model. Construct a small Shift/Scope witness, then use functionality in
    the supplied common original model; no reverse inclusion is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPolynomialShiftSyntax ArithmeticPolynomialShift ArithmeticModelCarrier ArithmeticShiftFunctionality ArithmeticFactTransport.
Module ArithmeticPolynomialWorkerSmallScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport.
Definition from_witness G B R K S C T n k t u v
 (MR:derives G (model B R (Succ B))) (MS:derives G (model K S (Succ K))) (MT:derives G (model C T (Succ C)))
 (BK:derives G (Le (ArithmeticPolynomialShiftSyntax.capacity n t) K)) (BC:derives G (Le K C))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HU:derives G (fact T (Succ C) Shift [k;t;u])) (HV:derives G (fact S (Succ K) Shift [k;t;v]))
 (SV:derives G (fact S (Succ K) Scope [Succ n;v])) :
 derives G (fact S (Succ K) Scope [Succ n;u]).
Proof.
 pose proof (ArithmeticModelCarrier.original_fact G K C S T Shift [k;t;v] BC MS MT HV) as HF.
 pose proof (ArithmeticShiftFunctionality.shift_unique G C T k t v u MT HF HU) as HE.
 eapply transport;[|exact SV].
 split;[apply eq_reflexivity|split;[exact HE|exact tt]].
Defined.
Definition recover G B R K S C T n k t u
 (MR:derives G (model B R (Succ B))) (MS:derives G (model K S (Succ K))) (MT:derives G (model C T (Succ C)))
 (BK:derives G (Le (ArithmeticPolynomialShiftSyntax.capacity n t) K)) (BC:derives G (Le K C))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HU:derives G (fact T (Succ C) Shift [k;t;u])) : derives G (fact S (Succ K) Scope [Succ n;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S BK) as PK;cbn [rename_formula] in PK;rewrite ArithmeticPolynomialShiftSyntax.capacity_rename in PK.
 pose proof (renaming _ _ Datatypes.S BC) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
 eapply ex_elim;[exact (ArithmeticPolynomialShift.construct G B R K S n k t MR MS BK HK HS)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply from_witness;[apply under;exact PR|apply under;exact PS|apply under;exact PT|apply under;exact PK|apply under;exact PC|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
End ArithmeticPolynomialWorkerSmallScope.
Print Assumptions ArithmeticPolynomialWorkerSmallScope.recover.
