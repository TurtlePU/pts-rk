(** All recorded masses are positive, including arbitrary opaque codes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticQuantifierBlocks
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticCertificateMassProgram ArithmeticCertificateMassViews.
Module ArithmeticCertificateMassPositive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram ArithmeticCertificateMassViews.ArithmeticCertificateMassViews.

Definition opaque_branch G V H t s : branch opaque_rule G V Zero Zero H (Succ V)
 (query t s) (Le (Succ Zero) s).
Proof.
 unfold branch;rewrite opaque_size;unfold raise;cbn [rename_formula rename_term].
 match goal with |-derives ?C _=>pose proof (argument C opaque_rule Zero Zero H (Succ V)
 Context [Var 0;Succ (Var 0)] [t;s] 1 eq_refl (here _ _)) as E end.
 rewrite opaque_size in E;cbn [nth] in E;eapply right_equality;[exact E|apply successor_monotone,zero].
Defined.
Definition pair_branch G V H t s : branch pair_rule G V Zero Zero H (Succ V)
 (query t s) (Le (Succ Zero) s).
Proof.
 unfold branch;rewrite pair_size;unfold raise;cbn [rename_formula rename_term].
 match goal with |-derives ?C _=>pose proof (argument C pair_rule Zero Zero H (Succ V)
 Context [pair_term (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [t;s] 1 eq_refl (here _ _)) as E end.
 rewrite pair_size in E;cbn [nth] in E;eapply right_equality;[exact E|apply successor_monotone,zero].
Defined.
Definition positive G V H t s (HM:derives G (model V H)) (HF:derives G (fact V H t s)) :
 derives G (Le (Succ Zero) s).
Proof. eapply cases;[|exact HM|exact HF];split;[apply opaque_branch|];split;[apply pair_branch|exact tt]. Defined.
End ArithmeticCertificateMassPositive.
