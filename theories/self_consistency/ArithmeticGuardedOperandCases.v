(** A typed operand either supplies the guarded worker at every domain grade
    or exposes its actual abstraction with both constructor fields. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses ArithmeticTypedHeadCases
 ArithmeticTypedSort ArithmeticTypedLiftFresh ArithmeticTypedBinders ArithmeticTypedApplication ArithmeticFusedSpineImages ArithmeticBinaryConstructors.
Module ArithmeticGuardedOperandCases.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Definition choose G P n D u T X (M:derives G (conditions P))(U:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D u T))
 (guarded:forall J f,ext G J f->derives J (Not (lam (rn f u)))->derives J (rename_formula f X))
 (functional:forall J f a t,ext G J f->derives J (Eq (rn f u)(binary TLam a t))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticTypedHeadCases.cases;[exact M|exact U| |].
 - intros J f v a m E;apply (guarded J f m).
   eapply ArithmeticFusedSpineImages.transfer;[apply ArithmeticEquality.symmetry;exact E|].
   destruct v;[apply ArithmeticTypedLiftFresh.variable_not_lambda|apply ArithmeticTypedSort.not_lambda].
 - intros J f kind a t m E;destruct kind.
   + apply (guarded J f m);eapply ArithmeticFusedSpineImages.transfer;[apply ArithmeticEquality.symmetry;exact E|apply ArithmeticTypedBinders.product_not_lambda].
   + exact (functional J f a t m E).
   + apply (guarded J f m);eapply ArithmeticFusedSpineImages.transfer;[apply ArithmeticEquality.symmetry;exact E|apply ArithmeticTypedApplication.not_lambda].
Qed.
End ArithmeticGuardedOperandCases.
Print Assumptions ArithmeticGuardedOperandCases.choose.
