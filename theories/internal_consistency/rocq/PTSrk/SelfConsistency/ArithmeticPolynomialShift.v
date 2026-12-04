(** Construct an actual Shift and its output scope in a polynomial target.
    The former exponential construction is used only in an existentially
    eliminated temporary model. Neither it nor its storage is a premise or
    a component of the returned destination capacity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftScope
 ArithmeticOriginalModelExistence ArithmeticShiftPolynomial ArithmeticPairSquaring
 ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecovery ArithmeticPolynomialShiftSyntax.
Module ArithmeticPolynomialShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPolynomialShiftSyntax.ArithmeticPolynomialShiftSyntax.
Definition from_shift G B R W T V U n k t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (MU:derives G (model V U (Succ V)))
 (HC:derives G (Le (capacity n t) W)) (HK:derives G (Le k n))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (fact U (Succ V) Shift [k;t;u])) : derives G (result W T n k t).
Proof.
 pose proof (ArithmeticShiftPolynomial.bound G V U t k u MU HF) as HU.
 assert (HD:derives G (fact T (Succ W) Shift [k;t;u])).
 { eapply ArithmeticShiftHeadRecovery.recover;[exact MU|exact MT|exact HC|exact HF|apply shift_head;assumption]. }
 apply (introduce G W T n k t u HU HD).
 eapply ArithmeticShiftScope.scope_shift;[exact MT| |exact HD|].
 - eapply ArithmeticScopePolynomialRecovery.recover;[exact MR|exact MT|exact HC|exact HS|apply input_head].
 - eapply transitive;[apply output_head;exact HU|apply ArithmeticScopePolynomialRecovery.data_cover;exact HC].
Defined.
Definition with_model G B R W T V U n k t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (MU:derives G (model V U (Succ V)))
 (HC:derives G (Le (capacity n t) W))
 (HV:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t])) :
 derives G (result W T n k t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticShiftTotality.shift_total G B R V U n k t MR MU HV HK HS)|].
 unfold shift_formula;rewrite result_rename.
 eapply from_shift;[relax PR|relax PT|relax PU|relax PC|relax PK|relax PS|].
 eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G B R W T n k t
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (capacity n t) W))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t])) :
 derives G (result W T n k t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (ArithmeticShiftEnvelopes.limit B) (Succ (ArithmeticShiftEnvelopes.limit B)))|].
 unfold shift_formula;rewrite result_rename.
 eapply with_model;[relax PR|relax PT|eapply and_right;apply here|relax PC| |relax PK|relax PS].
 unfold shift_term;rewrite ArithmeticShiftEnvelopes.limit_rename;apply reflexive.
Defined.
Definition universal : derives []
 (All (All (All (All (All (All (All
 (Imp (model (Var 6) (Var 5) (Succ (Var 6)))
 (Imp (model (Var 4) (Var 3) (Succ (Var 4)))
 (Imp (Le (capacity (Var 2) (Var 0)) (Var 4))
 (Imp (Le (Var 1) (Var 2))
 (Imp (fact (Var 5) (Succ (Var 6)) Scope [Var 2;Var 0])
 (result (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))))))))).
Proof. do 7 apply all_intro;do 5 apply imp_intro;eapply construct;
 [do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
End ArithmeticPolynomialShift.
Print Assumptions ArithmeticPolynomialShift.from_shift.
Print Assumptions ArithmeticPolynomialShift.construct.
Print Assumptions ArithmeticPolynomialShift.universal.
