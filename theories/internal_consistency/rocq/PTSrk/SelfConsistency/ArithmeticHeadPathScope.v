(** Recover original Scope backwards through counted head paths. The first
    actual weak step supplies its source scope; no induction on path length
    or separate path-totality premise is needed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackScopes ArithmeticHeadPathProgram ArithmeticHeadPathZero.
Module ArithmeticHeadPathScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition identity_branch G V H N T W U n t j u
 (HS:derives G (fact U (Succ W) Scope [n;u])) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (fact U (Succ W) Scope [n;t]).
Proof.
 pose proof (push 2 V G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (ArithmeticHeadPathZero.identity_branch G V T (Succ N) H n t j u) as HE.
 unfold branch,raise in HE;cbn [rename_formula] in HE.
 unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
 eapply two_equal;[apply eq_reflexivity|apply symmetry;eapply and_right;exact HE|apply under;exact PS].
Defined.
Definition step_branch G V H N T B R W U n t j u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W)) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (fact U (Succ W) Scope [n;t]).
Proof.
 pose proof (push 6 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 6 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 6 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 6 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticReadbackScopeBounds.limit_rename in PC.
 unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as HI;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 eapply two_equal;[exact HN|exact HI|].
 eapply (ArithmeticReadbackScopes.scoped _ ArithmeticReadbackScopeSyntax.WeakRead false);
 [apply under;exact PC|apply under;exact PR|apply under;exact PU|apply under;exact PT|exact HW].
Defined.
Definition source_scope G V H N T B R W U n t j u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HS:derives G (fact U (Succ W) Scope [n;u])) : derives G (fact U (Succ W) Scope [n;t]).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G V H N T W U n t j u HS)|].
 split;[exact (step_branch G V H N T B R W U n t j u MR MU MT HC)|exact tt].
Defined.
End ArithmeticHeadPathScope.
Print Assumptions ArithmeticHeadPathScope.source_scope.
