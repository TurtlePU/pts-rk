(** The literal predicate-only checker trace and its independent EA deduction.
    A has variables w=0 and p=1; C universally quantifies p and then w. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTraceSyntax ArithmeticProgramTrace ArithmeticCheckerProgram ArithmeticCheckerRules
 ArithmeticCheckerCoverage ExplicitBinaryProofs ArithmeticClauseFormula ArithmeticFormulaScopes ArithmeticProgramScopes.
Import ListNotations.
Module ArithmeticCheckerArithmetization.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticProgramTrace.ArithmeticProgramTrace
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerCoverage.ArithmeticCheckerCoverage ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticFormulaScopes.ArithmeticFormulaScopes ArithmeticProgramScopes.ArithmeticProgramScopes.
Definition ProofPredicate:=functional(trace program(invoke ProofQuery[Var 0])).
Definition BottomPredicate:=functional(trace program(invoke BottomQuery[Var 0])).
Definition ProofTrace:=predicate_trace program(invoke ProofQuery[Var 0]).
Definition A:=predicate_trace program(invoke BottomQuery[Var 0]).
Definition C:=All(All(Not(embed A))).

Definition proof_trace_deduction:derives[](Imp(embed ProofTrace)(shift_formula ProofPredicate)):=
 trace_soundness program(invoke ProofQuery[Var 0]).
Definition checker_trace_deduction:derives[](Imp(embed A)(shift_formula BottomPredicate)):=
 trace_soundness program(invoke BottomQuery[Var 0]).
Definition checker_trace_closed_deduction:
 derives[](All(All(Imp(embed A)(shift_formula BottomPredicate)))).
Proof. apply all_intro,all_intro;exact checker_trace_deduction. Defined.
Theorem A_bounded:bounded(embed A).
Proof. apply predicate_trace_bounded. Qed.
Theorem A_scope:predicate_scope 2 A.
Proof. apply predicate_trace_scope;cbn [invoke tuple_term ArithmeticTreeCodes.ArithmeticTreeCodes.pair_term ArithmeticTreeCodes.ArithmeticTreeCodes.numeral opcode_number term_bound];lia. Qed.
Theorem C_closed:formula_scope 0 C.
Proof. change(formula_scope 2(embed A)/\True);split;[apply predicate_embed_scope,A_scope|exact I]. Qed.
Theorem C_bounded_matrix:bounded(Not(embed A)).
Proof. constructor;[exact A_bounded|constructor]. Qed.
Theorem proof_predicate_exact v:holds v ProofPredicate<->ExplicitBinaryProofs.proof_check(v 0)=true.
Proof.
 unfold ProofPredicate;rewrite trace_exact,invoke_value;cbn [map term_value];apply proof_query_exact.
Qed.
Theorem bottom_predicate_exact v:holds v BottomPredicate<->ExplicitBinaryProofs.proof_of_bottom(v 0)=true.
Proof.
 unfold BottomPredicate;rewrite trace_exact,invoke_value;cbn [map term_value];apply bottom_query_exact.
Qed.
Theorem proof_trace_exact v:
 (exists w,holds(extend w v)(embed ProofTrace))<->ExplicitBinaryProofs.proof_check(v 0)=true.
Proof.
 unfold ProofTrace;rewrite predicate_trace_exact,invoke_value;cbn [map term_value];apply proof_query_exact.
Qed.
Theorem A_exact v:
 (exists w,holds(extend w v)(embed A))<->ExplicitBinaryProofs.proof_of_bottom(v 0)=true.
Proof.
 unfold A;rewrite predicate_trace_exact,invoke_value;cbn [map term_value];apply bottom_query_exact.
Qed.
Theorem C_standard_exact v:holds v C<->forall p,ExplicitBinaryProofs.proof_of_bottom p=false.
Proof.
 change((forall p w,holds(extend w(extend p v))(embed A)->False)<->
   forall p,ExplicitBinaryProofs.proof_of_bottom p=false);split.
 - intros H p;destruct(ExplicitBinaryProofs.proof_of_bottom p)eqn:EP;[|reflexivity].
   exfalso;destruct(proj2(A_exact(extend p v))EP)as[w HW];exact(H p w HW).
 - intros H p w HW;assert(E:ExplicitBinaryProofs.proof_of_bottom p=true).
   { apply(A_exact(extend p v));exists w;exact HW. }
   rewrite H in E;discriminate.
Qed.
End ArithmeticCheckerArithmetization.
Print Assumptions ArithmeticCheckerArithmetization.checker_trace_deduction.
Print Assumptions ArithmeticCheckerArithmetization.checker_trace_closed_deduction.
Print Assumptions ArithmeticCheckerArithmetization.C_closed.
Print Assumptions ArithmeticCheckerArithmetization.proof_trace_exact.
Print Assumptions ArithmeticCheckerArithmetization.A_exact.
Print Assumptions ArithmeticCheckerArithmetization.C_standard_exact.
