(** The exhaustive normalized-function split for a source application.
    Every exhibited constructor field is bounded by the function itself. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticPairDeductions ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalAtomicView ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticAtomicApplyConstruction ArithmeticWorkerTransportNeutral ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticArgumentPruning.
Module ArithmeticTypedSourceHeadCases.
Import ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module A:=ArithmeticAtomicApplyConstruction.ArithmeticAtomicApplyConstruction.
Module W:=ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral.
Module J:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module N:=ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition point k f a b:=Eq f (W.head_term k a b).
Definition witnessed k f:=ArithmeticBoundedQuantifierBlocks.exists_block 2 f (point k (up 2 f) (Var 1) (Var 0)).
Definition neutral f:=Or (witnessed W.SortHead f) (Or (witnessed W.VariableHead f)
 (Or (witnessed W.ProductHead f) (witnessed W.ApplicationHead f))).
Definition classified f:=Or (lambda f) (neutral f).
Lemma point_rename k f a b rho:rename_formula rho (point k f a b)=point k (rename_term rho f) (rename_term rho a) (rename_term rho b).
Proof. destruct k;unfold point,W.head_term;cbn [rename_formula];first [rewrite ArithmeticArgumentPruning.unary_rename|rewrite binary_rename];reflexivity. Qed.
Lemma point_subst k f a b rho:subst_formula rho (point k f a b)=point k (subst_term rho f) (subst_term rho a) (subst_term rho b).
Proof. destruct k;reflexivity. Qed.
Lemma witnessed_rename k f rho:rename_formula rho (witnessed k f)=witnessed k (rename_term rho f).
Proof. unfold witnessed;rewrite block_rename,point_rename,up_rename;reflexivity. Qed.
Lemma neutral_rename f rho:rename_formula rho (neutral f)=neutral (rename_term rho f).
Proof. unfold neutral;cbn [rename_formula];rewrite !witnessed_rename;reflexivity. Qed.
Lemma classified_rename f rho:rename_formula rho (classified f)=classified (rename_term rho f).
Proof. unfold classified;cbn [rename_formula];rewrite lambda_rename,neutral_rename;reflexivity. Qed.
Definition pack G k f a b (H:derives G (Eq (W.head_term k a b) f)) (B:derives G (Le b f)):
 derives G (witnessed k f).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>b|_=>a end)).
 - intros [|[|i]] Hi;try lia;[exact B|].
   eapply right_equality;[exact H|]. destruct k;unfold W.head_term;apply ArithmeticCallBounds.forget_successor;
   first [apply first_bound|apply ArithmeticPairDeductions.right_bound].
 - rewrite point_subst,assign_up;apply symmetry;exact H.
Defined.
Definition lambda_case G f a b (H:derives G (Eq (binary TLam a b) f)):derives G (lambda f).
Proof.
 unfold lambda;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>b|_=>a end)).
 - intros [|[|i]] Hi;try lia.
   + eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor,second_bound].
   + eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor,first_bound].
 - rewrite lambda_point_subst,assign_up;apply symmetry;exact H.
Defined.
Definition from_shape G k a b f (H:derives G (Eq (A.shape k a b) f)):derives G (neutral f).
Proof.
 destruct k.
 - apply or_left;eapply (pack _ W.SortHead _ a Zero);[exact H|apply zero].
 - apply or_right,or_left;eapply (pack _ W.VariableHead _ a Zero);[exact H|apply zero].
 - apply or_right,or_right,or_left;eapply (pack _ W.ProductHead _ a b);[exact H|eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor,second_bound]].
 - apply or_right,or_right,or_right;eapply (pack _ W.ApplicationHead _ a b);[exact H|eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor,second_bound]].
Defined.
Definition atomic_branch G k P n f:branch (A.source_clause k) G (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
 (normal_table P) (Succ (normal_bound P)) (J.query J.AtomicNormal [n;f]) (neutral f).
Proof.
 unfold branch;rewrite A.local_size;unfold raise;rewrite neutral_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (A.source_clause k) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (J.slot J.AtomicNormal) [Var 0;A.shape k (Var 1) (Var 2)] [n;f] 1 (A.source_head k) (here _ _)) as HF end.
 cbn [nth] in HF;rewrite A.local_size in HF;eapply from_shape;exact HF.
Defined.
Definition from_atomic G P n f (M:derives G (conditions P)) (H:derives G (N.fact (normal_table P) (Succ (normal_bound P)) J.AtomicNormal [n;f])):
 derives G (neutral f).
Proof.
 eapply N.cases;[|exact (normal_model G P M)|exact H].
 split;[exact (atomic_branch G A.SortHead P n f)|split;[exact (atomic_branch G A.VariableHead P n f)|
 split;[exact (atomic_branch G A.ProductHead P n f)|split;[exact (atomic_branch G A.ApplicationHead P n f)|exact tt]]]].
Defined.
Theorem classify G P n f (M:derives G (conditions P)) (H:derives G (ArithmeticHereditaryNormalSyntax.normal P n f)):derives G (classified f).
Proof.
 eapply (N.cases G J.Normal _ _ _ _ _ [n;f]);[|exact (normal_model G P M)|exact H]. split;[|split;[|exact tt]].
 - pose proof (push 2 (normal_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   unfold branch,raise;rewrite classified_rename;apply or_right;eapply from_atomic;[apply under;exact PM|].
   pose proof (ArithmeticNormalAtomicView.atomic_branch G (normal_bound P) (syntax_table P) (Succ (syntax_bound P))
          (normal_table P) (Succ (normal_bound P)) n f) as AF.
   unfold branch,raise in AF;rewrite N.fact_rename in AF;exact AF.
 - unfold branch,raise;rewrite classified_rename;apply or_left.
   match goal with |-derives ?C _=>pose proof (argument C J.normal_lambda
    (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (J.slot J.Normal)
    [Var 0;binary TLam (Var 1) (Var 2)] [n;f] 1 eq_refl (here _ _)) as HF end.
   eapply lambda_case;exact HF.
Qed.
End ArithmeticTypedSourceHeadCases.
Print Assumptions ArithmeticTypedSourceHeadCases.classify.
