(** Original Context inversion, including the parent length and declaration
    scope. The empty clause is internally separated from an extension code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticClauseFormula
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticContextViewSyntax.
Module ArithmeticContextViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticContextViewSyntax.ArithmeticContextViewSyntax.
Definition empty_rejects_extension G B R n g a Q :
  branch context_empty G B R (Succ B) (invoke Context [n;binary GExtend g a]) Q.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _ =>pose proof (argument C context_empty R (Succ B) Context
    [Zero;atom GEmpty] [n;binary GExtend g a] 1 eq_refl (here _ _)) as HE end.
  cbn [nth] in HE;unfold binary,up in HE;rewrite unary_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact HE].
Defined.
Definition extended_step G B R n g a : branch context_extend G B R (Succ B)
  (invoke Context [n;binary GExtend g a]) (extension B R n g a).
Proof.
  unfold branch;change (derives (matrix context_extend R (Succ B) (invoke Context [n;binary GExtend g a])::context 3 B G)
    (raise 3 (extension B R n g a))).
  unfold raise;rewrite extension_rename.
  match goal with |-derives ?C _ =>
    pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)]
      [n;binary GExtend g a] 0 eq_refl (here _ _)) as Hlength;
    pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)]
      [n;binary GExtend g a] 1 eq_refl (here _ _)) as Hinput;
    pose proof (premise C context_extend R (Succ B) (invoke Context [n;binary GExtend g a])
      0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
    pose proof (premise C context_extend R (Succ B) (invoke Context [n;binary GExtend g a])
      1 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA
  end.
  cbn [nth] in Hlength,Hinput;unfold up in Hinput;rewrite binary_rename in Hinput.
  eapply ArithmeticContextViewSyntax.introduce.
  - apply under;exact (variable_bound 3 B G 0 ltac:(lia)).
  - apply symmetry;exact Hlength.
  - eapply two_equal;[apply eq_reflexivity|eapply binary_first;exact Hinput|exact HG].
  - eapply two_equal;[apply eq_reflexivity|eapply binary_second;exact Hinput|exact HA].
Defined.
Definition context_children G B R n g a (HL:derives G (model B R (Succ B)))
  (HF:derives G (fact R (Succ B) Context [n;binary GExtend g a])) : derives G (extension B R n g a).
Proof.
  eapply ArithmeticHornCases.checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [context_empty;context_extend] G B R (Succ B) (invoke Context [n;binary GExtend g a]) (extension B R n g a)).
  split;[apply empty_rejects_extension|split;[apply extended_step|exact tt]].
Defined.
End ArithmeticContextViews.
Print Assumptions ArithmeticContextViews.empty_rejects_extension.
Print Assumptions ArithmeticContextViews.context_children.
