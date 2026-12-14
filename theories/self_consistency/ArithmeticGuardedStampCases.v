(** Expose the actual selected-variable certificate under each guarded binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors.
Module ArithmeticGuardedStampCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGuardedStampProgram.ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors.ArithmeticGuardedStampConstructors.

Local Abbreviation fs:=(nat->term).
Definition head_args q (s:fs):=[s 0;source q s;stamp q s].
Definition callback G V T Z n t l X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall q (s:fs),
 derives K (Eq (s 0) (rename_term f n))->derives K (Eq (source q s) (rename_term f t))->derives K (Eq (stamp q s) (rename_term f l))->
 data K (rename_term f V) (rename_term f Z) q s->bound_body K (rename_term f V) (rename_term f T) q s->derives K (rename_formula f X).
Definition branch_case G q V T Z n t l X (go:callback G V T Z n t l X):branch (clause q) G V T (Succ V) Z (Succ V) (query n t l) X.
Proof.
 unfold branch,raise;eapply (go _ (fun i=>arity q+i) (ArithmeticFusedZeroFrameWitnesses.raised (arity q) V G _) q Var).
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;t;l] 0);[destruct q as [[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;t;l] 1);[destruct q as [[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;t;l] 2);[destruct q as [[]|[]|];reflexivity|apply here].
 - destruct q as [[]|[]|];try exact tt;split.
   all:first [eapply (recursive_premise _ _ T (Succ V) Z (Succ V) (query n t l) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ T (Succ V) Z (Succ V) (query n t l) 1);[cbn;lia|reflexivity|apply here]].
 - destruct q as [[]|[]|];try exact tt; eapply (external_premise _ _ T (Succ V) Z (Succ V) (query n t l) 0);[cbn;lia|reflexivity|apply here|cbn;lia|reflexivity|apply here].
Defined.
Theorem invert G V T Z n t l X (M:derives G (model V T (Succ V) Z)) (O:derives G (guarded Z V n t l)) (go:callback G V T Z n t l X):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply ArithmeticRelativeHornCases.member_instance;[exact M|eapply and_left;exact O|eapply and_right;exact O]].
 unfold program,kinds;cbn [map];repeat split;try exact tt.
 all:first [eapply (branch_case G (Leaf false) V T Z n t l X go)|eapply (branch_case G (Leaf true) V T Z n t l X go)|eapply (branch_case G (Binder false) V T Z n t l X go)|eapply (branch_case G (Binder true) V T Z n t l X go)|eapply (branch_case G ApplyNode V T Z n t l X go)].
Qed.
End ArithmeticGuardedStampCases.
Print Assumptions ArithmeticGuardedStampCases.invert.
