(** Transport each original weak-target and strong-readback clause to finite contextual beta reduction. All intermediate query bounds are computed from the local rule assignments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackScopeSyntax
 ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta ArithmeticContextualBetaRules ArithmeticReadbackBetaSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticPairDeductions.
Module ArithmeticReadbackBetaBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
 ArithmeticReadbackBetaSyntax.ArithmeticReadbackBetaSyntax.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation star:=ArithmeticContextualBeta.model.
Local Abbreviation budget:=ArithmeticContextualBetaRules.budget.
Section Rule.
Variables (G:list formula) (V W R m T N d Z n t c u:term).
Hypotheses (M:derives G (star W R m N d Z)) (L:derives G (Le (budget V) W)) (I:derives G (before (property V W T Z) c)).
Definition branch_for cl op:=branch cl G V R m T (Succ V) (query op [n;t;c;u]) (reach W Z n t u).
Local Ltac start cl op args k :=
 let PM:=fresh "PM" in pose proof (push k V G _ M) as PM;unfold raise in PM;rewrite ArithmeticContextualBeta.model_rename in PM;
 let PI:=fresh "PI" in pose proof (push k V G _ I) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI;
 unfold branch_for,branch,raise;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename;
 match goal with |-derives ?K _=>
 pose proof (argument K cl R m T (Succ V) (slot op) args [n;t;c;u] 0 eq_refl (here _ _)) as E0;
 pose proof (argument K cl R m T (Succ V) (slot op) args [n;t;c;u] 1 eq_refl (here _ _)) as E1;
 pose proof (argument K cl R m T (Succ V) (slot op) args [n;t;c;u] 2 eq_refl (here _ _)) as E2;
 pose proof (argument K cl R m T (Succ V) (slot op) args [n;t;c;u] 3 eq_refl (here _ _)) as E3;
 cbn [nth] in E0,E1,E2,E3
 end.
Local Ltac transport E0 E1 E3 :=
 match type of E0 with derives ?K (Eq ?a ?a')=>
 match type of E1 with derives _ (Eq ?b ?b')=>
 match type of E3 with derives _ (Eq ?v ?v')=>
 eapply (ArithmeticFactTransport.transport K _ _ Context [a;b;v] [a';b';v']);[exact ((E0,(E1,(E3,tt))))|] end end end.
Local Ltac room:=apply under;eapply ArithmeticContextualBetaRules.local_bound;[vm_compute;lia|vm_compute;lia|exact L].
Local Ltac obs PI E2 cl op k j q a b cert v lt name:=
 match goal with |-derives ?K _=>
 let F:=fresh "premise" in pose proof (recursive_premise K cl R m T (Succ V) (query op [n;t;c;u]) j (slot (operation q)) [a;b;cert;v]
 ltac:(cbn;lia) eq_refl (here _ _)) as F;
 assert (name:derives K (reach (up k W) (up k Z) a b v)) by
 (eapply (child _ q (up k V) (up k W) (up k T) (up k Z) a b cert v (up k c));
  [apply under;exact PI|eapply right_equality;[exact E2|lt]|exact F])
 end.
Local Ltac identity PM:=eapply ArithmeticContextualBeta.refl;[apply under;exact PM|room].
Local Ltac application PM F U:=eapply ArithmeticContextualBetaRules.app;[apply under;exact PM|exact F|exact U|room].
Local Ltac binder PM q F U:=eapply (ArithmeticWorkerBodyParallelProgram.binder_closed _ q);
 [eapply ArithmeticContextualBeta.pass_closed;apply under;exact PM|exact F|exact U|room].
Definition beta:branch_for target_beta WeakTarget.
Proof.
 start target_beta WeakTarget [(Var 0);(binary TApp (binary TLam (Var 1) (Var 2)) (Var 3));(binary SContract (Var 4) (Var 5));(Var 6)] 7.
 match goal with |-derives ?K _=>pose proof (external_premise K target_beta R m T (Succ V) (query WeakTarget [n;t;c;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as S end.
 transport E0 E1 E3;eapply (ArithmeticWorkerBodyParallelProgram.beta_closed _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 2) (Var 3));[eapply ArithmeticContextualBeta.pass_closed;apply under;exact PM|identity PM|identity PM|exact S|room].
Defined.
Definition weak_function:branch_for target_function WeakTarget.
Proof.
 start target_function WeakTarget [(Var 0);(binary TApp (Var 1) (Var 2));(unary SAppLeft (Var 3));(binary TApp (Var 4) (Var 2))] 5.
 obs PI E2 target_function WeakTarget 5 0 WeakRead (Var 0) (Var 1) (Var 3) (Var 4) ltac:(apply ArithmeticPairDeductions.right_bound) F.
 transport E0 E1 E3;eapply ArithmeticContextualBetaRules.app;[apply under;exact PM|exact F|identity PM|room].
Defined.
Definition atomic:branch_for read_atomic ReadN.
Proof.
 start read_atomic ReadN [(Var 0);(Var 1);(unary CVar (Var 2));(Var 3)] 4.
 obs PI E2 read_atomic ReadN 4 0 AtomicRead (Var 0) (Var 1) (Var 2) (Var 3) ltac:(apply ArithmeticPairDeductions.right_bound) F.
 transport E0 E1 E3;exact F.
Defined.
Definition expand:branch_for read_expand ReadN.
Proof.
 start read_expand ReadN [(Var 0);(Var 1);(binary CConversion (Var 2) (Var 3));(Var 4)] 6.
 obs PI E2 read_expand ReadN 6 0 WeakRead (Var 0) (Var 1) (Var 2) (Var 5) ltac:(apply ArithmeticBinaryConstructors.first_bound) F.
 obs PI E2 read_expand ReadN 6 1 NormalRead (Var 0) (Var 5) (Var 3) (Var 4) ltac:(apply ArithmeticBinaryConstructors.second_bound) U.
 transport E0 E1 E3;eapply ArithmeticContextualBeta.compose;[apply under;exact PM|room|exact F|exact U].
Defined.
Definition abstraction:branch_for read_lambda ReadN.
Proof.
 start read_lambda ReadN [(Var 0);(binary TLam (Var 1) (Var 2));(binary CAbstraction (Var 3) (Var 4));(binary TLam (Var 5) (Var 6))] 7.
 obs PI E2 read_lambda ReadN 7 0 NormalRead (Var 0) (Var 1) (Var 3) (Var 5) ltac:(apply ArithmeticBinaryConstructors.first_bound) F.
 obs PI E2 read_lambda ReadN 7 1 NormalRead (Succ (Var 0)) (Var 2) (Var 4) (Var 6) ltac:(apply ArithmeticBinaryConstructors.second_bound) U.
 transport E0 E1 E3;binder PM true F U.
Defined.
Definition product:branch_for read_product ReadA.
Proof.
 start read_product ReadA [(Var 0);(binary TPi (Var 1) (Var 2));(binary TPi (Var 3) (Var 4));(binary TPi (Var 5) (Var 6))] 7.
 obs PI E2 read_product ReadA 7 0 NormalRead (Var 0) (Var 1) (Var 3) (Var 5) ltac:(apply ArithmeticBinaryConstructors.first_bound) F.
 obs PI E2 read_product ReadA 7 1 NormalRead (Succ (Var 0)) (Var 2) (Var 4) (Var 6) ltac:(apply ArithmeticBinaryConstructors.second_bound) U.
 transport E0 E1 E3;binder PM false F U.
Defined.
Definition applied:branch_for read_application ReadA.
Proof.
 start read_application ReadA [(Var 0);(binary TApp (Var 1) (Var 2));(binary TApp (Var 3) (Var 4));(binary TApp (Var 5) (Var 6))] 7.
 obs PI E2 read_application ReadA 7 0 AtomicRead (Var 0) (Var 1) (Var 3) (Var 5) ltac:(apply ArithmeticBinaryConstructors.first_bound) F.
 obs PI E2 read_application ReadA 7 1 NormalRead (Var 0) (Var 2) (Var 4) (Var 6) ltac:(apply ArithmeticBinaryConstructors.second_bound) U.
 transport E0 E1 E3;application PM F U.
Defined.
Definition sort:branch_for read_sort ReadA.
Proof.
 start read_sort ReadA [(Var 0);(unary TSort (Var 1));(atom TSort);(unary TSort (Var 1))] 2.
 transport E0 E1 E3;identity PM.
Defined.
Definition variable:branch_for read_variable ReadA.
Proof.
 start read_variable ReadA [(Var 0);(unary TVar (Var 1));(atom TVar);(unary TVar (Var 1))] 2.
 transport E0 E1 E3;identity PM.
Defined.
End Rule.
End ArithmeticReadbackBetaBranches.
Print Assumptions ArithmeticReadbackBetaBranches.expand.
