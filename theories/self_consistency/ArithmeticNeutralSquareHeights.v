(** Fixed heights for the codomain readback construction. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermTowerBounds ArithmeticProjectedBinderHeight ArithmeticElementaryForwardSyntax ArithmeticSubstitutionInterchangeModelBounds ArithmeticTypedModelSyntax.
Module ArithmeticNeutralSquareHeights.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Opaque height iterate.
Local Ltac2 measure_goal () :=
 lazy_match! goal with [|-height ?t=_]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in exact $p end.
Lemma forward : ArithmeticElementaryForwardSyntax.fixed_height=1706.
Proof. unfold ArithmeticElementaryForwardSyntax.fixed_height;measure_goal (). Qed.
Lemma interchange : height (ArithmeticSubstitutionInterchangeModelBounds.output (Var 0))=249.
Proof. measure_goal (). Qed.
Lemma original_normal : height (ArithmeticTypedModelSyntax.normal_limit (Var 0))=58.
Proof. measure_goal (). Qed.
End ArithmeticNeutralSquareHeights.
Print Assumptions ArithmeticNeutralSquareHeights.forward.
