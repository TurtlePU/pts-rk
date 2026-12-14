(** Lookup provenance at the exact point a lambda appears at a non-lambda
    source. Expose the literal variable, its decoded de Bruijn index and the
    original lookup, without requiring typing of the contracted raw term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseArguments ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticArgumentPruning ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticWorkerBodyParallelResetGrade ArithmeticWorkerBodyParallelHead ArithmeticFusedRetainedLambda ArithmeticRawReplacementProgram ArithmeticRelativeArgumentPruning ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.
Module ArithmeticRankedSelectionOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation name:=(unary TVar).
Theorem classify G W R k x t a b X (M:derives G (model W R (Succ W))) (H:derives G (fact R (Succ W) Substitute [k;x;t;Lam a b]))
 (use:forall J f j,ext G J f->derives J (Eq (rename_term f t) (name j))->derives J (fact (rename_term f R) (Succ (rename_term f W)) Natural [j;rename_term f k])->derives J (Eq (rename_term f x) (Lam (rename_term f a) (rename_term f b)))->derives J (rename_formula f X))
 (retained:forall J f A c shifted,ext G J f->derives J (ArithmeticFusedRetainedLambda.fields (rename_term f W) (rename_term f R) (rename_term f k) (rename_term f x) (rename_term f t) (rename_term f a) (rename_term f b) A c shifted)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticArgumentPruning.checker G Substitute 3 TLam _ ArithmeticWorkerBodyParallelResetGrade.plan W R (Succ W) [k;x;t;Lam a b] (pair_term a b) eq_refl M H) as hh.
 eapply ArithmeticHornCases.run;[|exact hh];split;[|split;[|exact tt]].
 - unfold ArithmeticHornCases.branch,raise.
   match goal with |-derives ?K _=>
   let pre:=constr:(ArithmeticClauseArguments.premise K subst_selected R (Succ W) (invoke Substitute [k;x;t;Lam a b])) in
   let arg:=constr:(ArithmeticClauseArguments.argument K subst_selected R (Succ W) Substitute [Var 0;Var 1;name (Var 2);Var 1] [k;x;t;Lam a b]) in
   pose proof (arg 0 eq_refl (here _ _)) as ek;pose proof (arg 1 eq_refl (here _ _)) as ex;pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as ev;pose proof (pre 1 Natural [Var 2;Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as nat0 end.
   eapply (use _ (fun i=>3+i) (Var 2));[apply ArithmeticSourceModelWitnesses.under_block|apply symmetry;exact et| |].
   + eapply ArithmeticFactTransport.transport;[|exact nat0];split;[apply eq_reflexivity|split;[exact ek|exact tt]].
   + eapply transitivity;[apply symmetry;exact ex|];cbn [nth] in ev;unfold up in ev;rewrite binary_rename in ev;exact ev.
 - unfold ArithmeticHornCases.branch,raise.
   match goal with |-derives ?K _=>
   let rule:=constr:(subst_binder TLam) in let ys:=constr:([k;x;t;Lam a b]) in
   let args:=constr:(ArithmeticClauseArguments.argument K rule R (Succ W) Substitute [Var 0;Var 1;Lam (Var 2) (Var 3);Lam (Var 4) (Var 5)] ys) in
   let pre:=constr:(ArithmeticClauseArguments.premise K rule R (Succ W) (invoke Substitute ys)) in
   pose proof (args 0 eq_refl (here _ _)) as ei;pose proof (args 1 eq_refl (here _ _)) as eu;pose proof (args 2 eq_refl (here _ _)) as et;
   pose proof (args 3 eq_refl (here _ _)) as ez;pose proof (pre 0 Shift [Zero;Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as sh;
   pose proof (pre 1 Substitute [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as sa;
   pose proof (pre 2 Substitute [Succ (Var 0);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as sb end.
   cbn [nth] in ez;unfold up in ez;rewrite ArithmeticBinaryConstructors.binary_rename in ez.
   eapply (retained _ (fun i=>7+i) (Var 2) (Var 3) (Var 6));[apply ArithmeticSourceModelWitnesses.under_block|].
   apply and_intro;[apply symmetry;exact et|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|exact sh];split;[apply eq_reflexivity|split;[exact eu|split;[apply eq_reflexivity|exact tt]]].
   + apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact sa]|eapply ArithmeticFactTransport.transport;[|exact sb]].
     * split;[exact ei|split;[exact eu|split;[apply eq_reflexivity|split;[eapply ArithmeticBinaryConstructors.binary_first;exact ez|exact tt]]]].
     * split;[apply successor;exact ei|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply ArithmeticBinaryConstructors.binary_second;exact ez|exact tt]]]].
Qed.
Theorem single G W R k x t a b X (M:derives G (model W R (Succ W))) (H:derives G (fact R (Succ W) Substitute [k;x;t;Lam a b])) (N:derives G (Not (lambda t)))
 (use:forall J f j,ext G J f->derives J (Eq (rename_term f t) (name j))->derives J (fact (rename_term f R) (Succ (rename_term f W)) Natural [j;rename_term f k])->derives J (Eq (rename_term f x) (Lam (rename_term f a) (rename_term f b)))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (classify G W R k x t a b X M H use);intros J f A c w m fields;apply false_elim.
 pose proof (m _ N) as nn;unfold Not in nn;cbn [rename_formula] in nn;rewrite lambda_rename in nn.
 eapply imp_elim;[exact nn|];eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;eapply and_left;exact fields|apply ArithmeticTypedEnvironment.lambda_intro].
Qed.
Theorem environment G W R d T h n E t a b X (M:derives G (ArithmeticRawReplacementProgram.model W R d T h)) (H:derives G (ArithmeticRawReplacementProgram.fact T h ArithmeticRawReplacementProgram.Replace [n;E;t;Lam a b])) (N:derives G (Not (lambda t)))
 (use:forall J f j i,ext G J f->derives J (Eq (rename_term f t) (name j))->derives J (fact (rename_term f R) (rename_term f d) Natural [j;i])->derives J (ArithmeticRawReplacementProgram.fact (rename_term f T) (rename_term f h) ArithmeticRawReplacementProgram.Get [rename_term f E;i;Lam (rename_term f a) (rename_term f b)])->derives J (rename_formula f X)):derives G X.
Proof.
 assert (H0:derives G (ArithmeticRelativeHornActions.program_at [ArithmeticRawReplacementProgram.variable_rule;ArithmeticRawReplacementProgram.binder_rule true] W R d T h (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;Lam a b]))).
 { eapply ArithmeticRelativeArgumentPruning.prune;[apply ArithmeticWorkerBodyParallelHead.output_plan|reflexivity|];eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticRawReplacementProgram.selection|];eapply ArithmeticRelativeHornCases.member_instance;[exact M|eapply and_left;exact H|eapply and_right;exact H]. }
 eapply ArithmeticRelativeHornCases.run;[|exact H0];split;[|split;[|exact tt]].
 - unfold ArithmeticRelativeHornCases.branch,raise.
   match goal with |-derives ?K _=>
   let cl:=constr:(ArithmeticRawReplacementProgram.variable_rule) in let sl:=constr:(ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) in let pr:=constr:(ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;Lam a b]) in
   let arg:=constr:(ArithmeticRelativeHornArguments.argument K cl R d T h sl [Var 0;Var 1;name (Var 2);Var 4] [n;E;t;Lam a b]) in
   pose proof (arg 1 eq_refl (here _ _)) as ee;pose proof (arg 2 eq_refl (here _ _)) as et;pose proof (arg 3 eq_refl (here _ _)) as ev;pose proof (ArithmeticRelativeHornArguments.recursive_premise K cl R d T h pr 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as get0;pose proof (ArithmeticRelativeHornArguments.external_premise K cl R d T h pr 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nat0 end.
   eapply (use _ (fun i=>5+i) (Var 2) (Var 3));[apply ArithmeticSourceModelWitnesses.under_block|apply symmetry;exact et|exact nat0|].
   cbn [nth] in ev;unfold up in ev;rewrite binary_rename in ev;eapply ArithmeticFactTransport.transport;[|exact get0];split;[exact ee|split;[apply eq_reflexivity|split;[exact ev|exact tt]]].
 - pose proof (push 7 W G _ N) as pn;unfold raise,Not in pn;cbn [rename_formula] in pn;rewrite lambda_rename in pn.
   unfold ArithmeticRelativeHornCases.branch,raise;apply false_elim;eapply imp_elim;[apply under;exact pn|].
   eapply ArithmeticTypedShiftLambda.shape_equal;[|apply ArithmeticTypedEnvironment.lambda_intro];exact (ArithmeticRelativeHornArguments.argument _ (ArithmeticRawReplacementProgram.binder_rule true) R d T h (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Lam (Var 2) (Var 3);Lam (Var 4) (Var 5)] [n;E;t;Lam a b] 2 eq_refl (here _ _)).
Qed.
End ArithmeticRankedSelectionOrigin.
Print Assumptions ArithmeticRankedSelectionOrigin.classify.
Print Assumptions ArithmeticRankedSelectionOrigin.single.
Print Assumptions ArithmeticRankedSelectionOrigin.environment.
