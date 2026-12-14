(** Transport of the existing trace/count output, preserving its literal
    witness and exact count. No re-quotation or enclosing-table bound is used. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticHeadReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBudget ArithmeticNeutralTraceAtomic ArithmeticNeutralTraceOutput.
Module ArithmeticTraceOutputTransport.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticNeutralTraceOutput.ArithmeticNeutralTraceOutput.
Definition context_equal G B W H Z K i n m t q j v (HE:derives G (Eq n m))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i m t q j v).
Proof.
 pose proof (eq_subst G n m (result (shift_term B) (shift_term W) (shift_term H) (shift_term Z) (shift_term K)
 (shift_term i) (Var 0) (shift_term t) (shift_term q) (shift_term j) (shift_term v))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition target_equal G B W H Z K i n t q j v u (HE:derives G (Eq v u))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K i n t q j u).
Proof.
 pose proof (eq_subst G v u (result (shift_term B) (shift_term W) (shift_term H) (shift_term Z) (shift_term K)
 (shift_term i) (shift_term n) (shift_term t) (shift_term q) (shift_term j) (Var 0))) as D.
 unfold inst in D;rewrite !result_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition reindex G B W H Z K T m i p n t q j v
 (MH:derives G (ArithmeticReadbackTraceProgram.model W T m H))
 (HC:derives G (Le (trace_limit B) W))
 (HI:derives G (Le i p)) (HP:derives G (Le p B)) (HQ:derives G (Le q B))
 (HR:derives G (result B W H Z K i n t q j v)) : derives G (result B W H Z K p n t q j v).
Proof.
 pose proof (renaming _ _ S MH) as PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite trace_limit_rename in PC.
 pose proof (renaming _ _ S HI) as PI;cbn [rename_formula] in PI.
 pose proof (renaming _ _ S HP) as PP;cbn [rename_formula] in PP.
 pose proof (renaming _ _ S HQ) as PQ;cbn [rename_formula] in PQ.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename.
 eapply introduce.
 - eapply and_left;eapply and_right;apply here.
 - eapply ArithmeticNeutralTraceAtomic.reindex;
   [apply under;exact PM|apply under;exact PM|apply under;exact PC|apply under;exact PI|apply under;exact PP|apply under;exact PQ|
    eapply and_left;eapply and_right;apply here|eapply and_left;eapply and_right;eapply and_right;apply here].
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticTraceOutputTransport.
Print Assumptions ArithmeticTraceOutputTransport.reindex.
Print Assumptions ArithmeticTraceOutputTransport.target_equal.
