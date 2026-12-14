(** At an actual typed source operand of grade at most two, recover the
    inner argument, its strict grade and both typed normalized lambda rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticProjectedBinderWeakening ArithmeticSourceBinderOffsets
 ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedZeroHead ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterSourceSelect ArithmeticTypedProductGrades
 ArithmeticFusedHigherLambdaDescent.
Module ArithmeticFusedHigherRankTwoLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation rn:=rename_term.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition inner G P n D x T s r A t U Z (mp:derives G (conditions P))(source:derives G (arg P n D x T s r))
 (head:derives G (Eq x (lam A t)))(rank:derives G (Le r two))(tu:derives G (typing P n D U A))(nu:derives G (nf P n U))
 (use:forall J f C a av c,mv G J f->derives J (Eq (rn f T)(pi (rn f A) C))->
 derives J (arg (rename_parameters f P)(rn f n)(rn f D)(rn f U)(rn f A)a av)->derives J (Le av one)->
 derives J (work true (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)C c)->derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply ArithmeticFusedHigherLambdaDescent.open_call;[exact mp|exact source|exact head|exact tu|exact nu|].
 intros J f C a av c cv move shape input bounds digit rows.
 eapply (use J f C a av c);[exact move|exact shape|exact input| |exact rows].
 apply ArithmeticDiscreteOrder.reflects;eapply transitive;[exact (and_left _ _ _ bounds)|exact (move _ rank)].
Defined.
End ArithmeticFusedHigherRankTwoLambda.
Print Assumptions ArithmeticFusedHigherRankTwoLambda.inner.
