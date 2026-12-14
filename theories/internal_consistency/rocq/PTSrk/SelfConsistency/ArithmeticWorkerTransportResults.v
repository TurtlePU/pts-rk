(** One bounded success certificate for application and substitution, retaining
    the original output Shift and the actual destination worker fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticOrderDeductions ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticWorkerTransportSyntax.
Module ArithmeticWorkerTransportResults.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Definition result P Z V op xs k u:=BEx (worker_bound P)
 (And (fact (shift_term V) (Succ (shift_term Z)) (slot op) (map shift_term xs++[Var 0]))
 (shifted (rename_parameters Datatypes.S P) (shift_term k) (shift_term u) (Var 0))).
Lemma result_bounded P Z V op xs k u : bounded (result P Z V op xs k u).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma list_shift_rename f xs : map (rename_term (lift_rename f)) (map shift_term xs)=map shift_term (map (rename_term f) xs).
Proof. rewrite !map_map;apply map_ext;intro t;apply rename_shift. Qed.
Lemma list_shift_subst f xs : map (subst_term (lift_subst f)) (map shift_term xs)=map shift_term (map (subst_term f) xs).
Proof. rewrite !map_map;apply map_ext;intro t;apply lift_shift. Qed.
Lemma list_inst v xs : map (subst_term (replace_zero v)) (map shift_term xs)=xs.
Proof. rewrite map_map;transitivity (map (fun x=>x) xs);[apply map_ext;intro t;apply instantiate_shift_term|apply map_id]. Qed.
Lemma result_rename P Z V op xs k u f : rename_formula f (result P Z V op xs k u)=
 result (rename_parameters f P) (rename_term f Z) (rename_term f V) op (map (rename_term f) xs) (rename_term f k) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite fact_rename,shifted_rename,parameters_shift,!rename_shift,map_app,list_shift_rename;cbn [map rename_term lift_rename];rewrite ?rename_shift;reflexivity. Qed.
Lemma result_subst P Z V op xs k u f : subst_formula f (result P Z V op xs k u)=
 result (subst_parameters f P) (subst_term f Z) (subst_term f V) op (map (subst_term f) xs) (subst_term f k) (subst_term f u).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite fact_subst,shifted_subst,ArithmeticWorkerTransportSyntax.parameters_shift_subst,!lift_shift,map_app,list_shift_subst;cbn [map subst_term lift_subst];rewrite ?lift_shift;reflexivity. Qed.
Definition introduce G P Z V op xs k u v (BV:derives G (Le v (worker_bound P)))
 (HF:derives G (fact V (Succ Z) (slot op) (xs++[v]))) (HS:derives G (shifted P k u v)) : derives G (result P Z V op xs k u).
Proof. apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst,shifted_subst,parameters_inst,map_app,list_inst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact BV|apply and_intro;assumption]. Defined.
Definition application P Z V r n f a k u:=result P Z V Apply [r;n;f;a] k u.
Definition substitution P Z V r m n t a k u:=result P Z V SubstituteForm [r;m;n;t;a] k u.
Lemma application_rename P Z V r n g a k u f : rename_formula f (application P Z V r n g a k u)=
 application (rename_parameters f P) (rename_term f Z) (rename_term f V) (rename_term f r) (rename_term f n) (rename_term f g) (rename_term f a) (rename_term f k) (rename_term f u).
Proof. unfold application;rewrite result_rename;reflexivity. Qed.
Lemma substitution_rename P Z V r m n t a k u f : rename_formula f (substitution P Z V r m n t a k u)=
 substitution (rename_parameters f P) (rename_term f Z) (rename_term f V) (rename_term f r) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f a) (rename_term f k) (rename_term f u).
Proof. unfold substitution;rewrite result_rename;reflexivity. Qed.
Definition application_limit P:=query Apply [worker_bound P;worker_bound P;worker_bound P;worker_bound P;worker_bound P].
Definition substitution_limit P:=query SubstituteForm [worker_bound P;worker_bound P;worker_bound P;worker_bound P;worker_bound P;worker_bound P].
Lemma application_limit_rename P f : rename_term f (application_limit P)=application_limit (rename_parameters f P).
Proof. unfold application_limit,query;rewrite invoke_rename;reflexivity. Qed.
Lemma substitution_limit_rename P f : rename_term f (substitution_limit P)=substitution_limit (rename_parameters f P).
Proof. unfold substitution_limit,query;rewrite invoke_rename;reflexivity. Qed.
Definition application_head G P Z r n f a v (HC:derives G (Le (application_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le f (worker_bound P))) (BA:derives G (Le a (worker_bound P))) (BV:derives G (Le v (worker_bound P))) :
 derives G (Le (query Apply [r;n;f;a;v]) Z).
Proof. eapply transitive;[|exact HC];unfold query,application_limit;apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact BR|];apply pair_monotone;[exact BN|];apply pair_monotone;[exact BF|];apply pair_monotone;[exact BA|];apply pair_monotone;[exact BV|apply reflexive]. Defined.
Definition substitution_head G P Z r m n t a v (HC:derives G (Le (substitution_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BM:derives G (Le m (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BT:derives G (Le t (worker_bound P))) (BA:derives G (Le a (worker_bound P))) (BV:derives G (Le v (worker_bound P))) :
 derives G (Le (query SubstituteForm [r;m;n;t;a;v]) Z).
Proof. eapply transitive;[|exact HC];unfold query,substitution_limit;apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact BR|];apply pair_monotone;[exact BM|];apply pair_monotone;[exact BN|];apply pair_monotone;[exact BT|];apply pair_monotone;[exact BA|];apply pair_monotone;[exact BV|apply reflexive]. Defined.
End ArithmeticWorkerTransportResults.
Print Assumptions ArithmeticWorkerTransportResults.introduce.
Print Assumptions ArithmeticWorkerTransportResults.application_head.
Print Assumptions ArithmeticWorkerTransportResults.substitution_head.
