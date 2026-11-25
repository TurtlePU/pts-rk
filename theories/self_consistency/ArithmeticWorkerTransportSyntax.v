(** A destination worker and its bounded output are conclusions; the original value Shift is retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticOrderDeductions ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNaturalitySetup.
Module ArithmeticWorkerTransportSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticStructuralCallBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Definition target_model P Z V:=ArithmeticHereditaryFacts.model Z (completion_table P) (Succ (completion_bound P)) V (Succ Z).
Lemma target_model_rename P Z V f : rename_formula f (target_model P Z V)=target_model (rename_parameters f P) (rename_term f Z) (rename_term f V).
Proof. unfold target_model;rewrite ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Definition replacement_limit P:=query Replace [worker_bound P;worker_bound P;worker_bound P;worker_bound P;worker_bound P].
Lemma replacement_limit_rename P f : rename_term f (replacement_limit P)=replacement_limit (rename_parameters f P).
Proof. unfold replacement_limit,query;rewrite invoke_rename;reflexivity. Qed.
Definition certificate P Z V r n k F t u:=BEx (worker_bound P)
 (And (fact (shift_term V) (Succ (shift_term Z)) (slot Replace) [shift_term r;shift_term n;shift_term F;shift_term t;Var 0])
 (shifted (rename_parameters Datatypes.S P) (shift_term k) (shift_term u) (Var 0))).
Lemma certificate_bounded P Z V r n k F t u : bounded (certificate P Z V r n k F t u).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename P Z V r n k F t u f : rename_formula f (certificate P Z V r n k F t u)=
 certificate (rename_parameters f P) (rename_term f Z) (rename_term f V) (rename_term f r) (rename_term f n) (rename_term f k) (rename_term f F) (rename_term f t) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite fact_rename,shifted_rename,parameters_shift,!rename_shift;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma parameters_shift_subst P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Lemma certificate_subst P Z V r n k F t u f : subst_formula f (certificate P Z V r n k F t u)=
 certificate (subst_parameters f P) (subst_term f Z) (subst_term f V) (subst_term f r) (subst_term f n) (subst_term f k) (subst_term f F) (subst_term f t) (subst_term f u).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite fact_subst,shifted_subst,parameters_shift_subst,!lift_shift;cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G P Z V r n k F t u v (BV:derives G (Le v (worker_bound P)))
 (HR:derives G (fact V (Succ Z) (slot Replace) [r;n;F;t;v])) (HS:derives G (shifted P k u v)) : derives G (certificate P Z V r n k F t u).
Proof. apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero];rewrite fact_subst,shifted_subst,parameters_inst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact BV|apply and_intro;assumption]. Defined.
Definition head_bound G P Z r n F t v (HC:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le t (worker_bound P))) (BV:derives G (Le v (worker_bound P))) :
 derives G (Le (query Replace [r;n;F;t;v]) Z).
Proof. eapply transitive;[|exact HC];unfold query,replacement_limit;apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact BR|];apply pair_monotone;[exact BN|];apply pair_monotone;[exact BF|];apply pair_monotone;[exact BT|];apply pair_monotone;[exact BV|apply reflexive]. Defined.
Definition input_equal G P Z V r n k F t u q (HE:derives G (Eq t q)) (H:derives G (certificate P Z V r n k F t u)) : derives G (certificate P Z V r n k F q u).
Proof. pose proof (eq_subst G t q (certificate (rename_parameters Datatypes.S P) (shift_term Z) (shift_term V) (shift_term r) (shift_term n) (shift_term k) (shift_term F) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H). Defined.
End ArithmeticWorkerTransportSyntax.
Print Assumptions ArithmeticWorkerTransportSyntax.introduce.
Print Assumptions ArithmeticWorkerTransportSyntax.head_bound.
