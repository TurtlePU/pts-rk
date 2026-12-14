(** Add one original weak step to a counted head path in a fixed table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds.
Module ArithmeticStandardPrependCore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStandardBounds.ArithmeticStandardBounds.
Definition weak_field G N T n t w s k
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s])) :
 derives G (Le (nth k [n;t;w;s] Zero) N).
Proof. apply reflects;exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s] k HW). Defined.
Definition query_bound G N T V n t w s j u (HC:derives G (Le (limit N) V))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (BJ:derives G (Le j N)) (BU:derives G (Le u N)) : derives G (Le (ArithmeticStandardProgram.query n t j u) V).
Proof. eapply head_bound;[exact HC|exact (weak_field G N T n t w s 0 HW)|exact (weak_field G N T n t w s 1 HW)|exact BJ|exact BU]. Defined.
Definition path_step G N T V H n t w s j u (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HC:derives G (Le (limit N) V))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n s j u))
 (BJ:derives G (Le (Succ j) N)) (BU:derives G (Le u N)) : derives G (ArithmeticHeadPathProgram.fact V H n t (Succ j) u).
Proof.
 eapply ArithmeticHeadPathProgram.step;[exact MH|exact HP|exact HW| | |].
 - eapply transitive;[exact (weak_field G N T n t w s 2 HW)|exact (source_cover G N V HC)].
 - eapply transitive;[exact (weak_field G N T n t w s 3 HW)|exact (source_cover G N V HC)].
 - exact (query_bound G N T V n t w s (Succ j) u HC HW BJ BU).
Defined.
End ArithmeticStandardPrependCore.
Print Assumptions ArithmeticStandardPrependCore.path_step.
