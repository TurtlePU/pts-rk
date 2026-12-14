(** Comparing independently allocated prefixes compares their numerical
    carriers, never their table codes. Both actual model certificates stay
    available for the later transport of facts. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticParallelPassBudget ArithmeticTypingOffsetLimits
 ArithmeticTypingOffsetLimitActions ArithmeticTypingOffsetParameters ArithmeticSupportedLiftNumerics ArithmeticSupportedPrefixCapacity.
Module ArithmeticTypingOffsetLimitMonotonicity.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition fields (C h W F:term) i:=match i with 0=>F|1=>W|2=>h|_=>C end.
Section Comparison.
Context (G:list formula) (C C' h h' W W' F F':term)
 (HC:derives G (Le C C')) (HH:derives G (Le h h'))
 (HW:derives G (Le W W')) (HF:derives G (Le F F')).
Local Definition all i:derives G (Le (fields C h W F i) (fields C' h' W' F' i)).
Proof. destruct i as [|[|[|i]]];assumption. Defined.
Definition output : derives G (Le (ArithmeticTypingOffsetLimits.output C h W F)
 (ArithmeticTypingOffsetLimits.output C' h' W' F')).
Proof.
 pose proof (ArithmeticParallelPassBudget.expression_monotone
 (ArithmeticTypingOffsetLimits.output (Var 3) (Var 2) (Var 1) (Var 0)) G
 (fields C h W F) (fields C' h' W' F') all) as P.
 rewrite !ArithmeticTypingOffsetLimitActions.output_subst in P;exact P.
Defined.
Definition normal : derives G (Le (ArithmeticTypingOffsetLimits.output_aux C h W F)
 (ArithmeticTypingOffsetLimits.output_aux C' h' W' F')).
Proof.
 pose proof (ArithmeticParallelPassBudget.expression_monotone
 (ArithmeticTypingOffsetLimits.output_aux (Var 3) (Var 2) (Var 1) (Var 0)) G
 (fields C h W F) (fields C' h' W' F') all) as P.
 rewrite !ArithmeticTypingOffsetLimitActions.output_aux_subst in P;exact P.
Defined.
End Comparison.
Section Selected.
Context (G:list formula) (C C' h h' W W' D D':term)
 (HC:derives G (Le C C')) (HH:derives G (Le h h'))
 (HW:derives G (Le W W')) (HD:derives G (Le D D')).
Definition selected_output R N p R' N' p':derives G (Le
 (ArithmeticTypingOffsetParameters.out_bound (ArithmeticSupportedLiftNumerics.selected C R N h W D p))
 (ArithmeticTypingOffsetParameters.out_bound (ArithmeticSupportedLiftNumerics.selected C' R' N' h' W' D' p'))).
Proof. apply output;[exact HC|exact HH|exact HW|apply ArithmeticSupportedPrefixCapacity.floor_monotone;[exact HD|exact HH]]. Defined.
Definition selected_normal R N p R' N' p':derives G (Le
 (ArithmeticTypingOffsetParameters.out_aux_bound (ArithmeticSupportedLiftNumerics.selected C R N h W D p))
 (ArithmeticTypingOffsetParameters.out_aux_bound (ArithmeticSupportedLiftNumerics.selected C' R' N' h' W' D' p'))).
Proof. apply normal;[exact HC|exact HH|exact HW|apply ArithmeticSupportedPrefixCapacity.floor_monotone;[exact HD|exact HH]]. Defined.
End Selected.
End ArithmeticTypingOffsetLimitMonotonicity.
Print Assumptions ArithmeticTypingOffsetLimitMonotonicity.output.
Print Assumptions ArithmeticTypingOffsetLimitMonotonicity.normal.
Print Assumptions ArithmeticTypingOffsetLimitMonotonicity.selected_normal.
