(** Each WeakTarget entry in the original normalized checker is already a
    single superdevelopment, even when its contraction lies below several
    function applications. Its certificate depth costs no further rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackScopeSyntax
 ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta ArithmeticContextualBetaRules ArithmeticReadbackBetaSyntax ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticPairDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticSuperdevelopment ArithmeticSuperdevelopmentMonotonicity ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticDomainDeductions ArithmeticTermTowerBounds.
Module ArithmeticWeakSuperdevelopment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
 ArithmeticReadbackBetaSyntax.ArithmeticReadbackBetaSyntax.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation budget:=ArithmeticContextualBetaRules.budget.
Definition property V W T Z:=one WeakRead (shift_term V) (shift_term W) (shift_term T) (shift_term Z) (Var 0).
Lemma property_inst V W T Z c:inst c (property V W T Z)=one WeakRead V W T Z c.
Proof. unfold inst,property;rewrite one_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T Z f:rename_formula (lift_rename f) (property V W T Z)=property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f Z).
Proof. unfold property;rewrite one_rename,!rename_shift;reflexivity. Qed.
Definition child G V W T Z n t c u a (I:derives G (before (property V W T Z) a)) (L:derives G (Le (Succ c) a)) (F:derives G (ArithmeticCheckerFacts.fact T (Succ V) (slot WeakTarget) [n;t;c;u])):
 derives G (reach W Z n t u).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ _ _ I L) as H;rewrite property_inst in H;exact (use _ WeakRead _ _ _ _ _ _ _ _ H F). Defined.
Section Rule.
Variables (G:list formula) (V W R m T Z n t c u:term).
Hypotheses (M:derives G (super W R m Z)) (L:derives G (Le (budget V) W)) (I:derives G (before (property V W T Z) c)).
Definition branch_for cl op:=branch cl G V R m T (Succ V) (query op [n;t;c;u]) (reach W Z n t u).
Local Ltac start cl op args k :=
 let PM:=fresh "PM" in pose proof (push k V G _ M) as PM;unfold raise in PM;rewrite ArithmeticSuperdevelopment.model_rename in PM;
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
 (eapply (child _ (up k V) (up k W) (up k T) (up k Z) a b cert v (up k c));
  [apply under;exact PI|eapply right_equality;[exact E2|lt]|exact F])
 end.
Local Ltac identity PM:=eapply ArithmeticSuperdevelopment.refl;[apply under;exact PM|room].
Local Ltac application PM F U:=eapply ArithmeticSuperdevelopment.application;[apply under;exact PM|exact F|exact U|room].
Definition beta:branch_for target_beta WeakTarget.
Proof.
 start target_beta WeakTarget [(Var 0);(binary TApp (binary TLam (Var 1) (Var 2)) (Var 3));(binary SContract (Var 4) (Var 5));(Var 6)] 7.
 match goal with |-derives ?K _=>pose proof (external_premise K target_beta R m T (Succ V) (query WeakTarget [n;t;c;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as S end.
 transport E0 E1 E3;eapply (ArithmeticSuperdevelopment.beta _ _ _ _ _ _ _ _ (Var 1) (Var 2) (Var 3));[apply under;exact PM|identity PM|identity PM|exact S|room].
Defined.
Definition weak_function:branch_for target_function WeakTarget.
Proof.
 start target_function WeakTarget [(Var 0);(binary TApp (Var 1) (Var 2));(unary SAppLeft (Var 3));(binary TApp (Var 4) (Var 2))] 5.
 obs PI E2 target_function WeakTarget 5 0 WeakRead (Var 0) (Var 1) (Var 3) (Var 4) ltac:(apply ArithmeticPairDeductions.right_bound) F.
 transport E0 E1 E3;eapply ArithmeticSuperdevelopment.application;[apply under;exact PM|exact F|identity PM|room].
Defined.
End Rule.
Definition step G V W R m T Z n t c u (M:derives G (super W R m Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (I:derives G (before (property V W T Z) c)) (F:derives G (ArithmeticCheckerFacts.fact T (Succ V) (slot WeakTarget) [n;t;c;u])):derives G (reach W Z n t u).
Proof. eapply (ArithmeticNormalizedFacts.cases G WeakTarget);[split;[eapply beta;eassumption|split;[eapply weak_function;eassumption|exact tt]]|exact K|exact F]. Defined.
Definition at_certificate G V W R m T Z c (M:derives G (super W R m Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (I:derives G (before (property V W T Z) c)):derives G (one WeakRead V W T Z c).
Proof.
 pose proof (push 3 V G _ M) as MP;unfold raise in MP;rewrite ArithmeticSuperdevelopment.model_rename in MP.
 pose proof (push 3 V G _ L) as LP;unfold raise,budget in LP;cbn [rename_formula] in LP;rewrite ArithmeticTermTowerBounds.iterate_rename in LP.
 pose proof (push 3 V G _ K) as KP;unfold raise in KP;rewrite ArithmeticNormalizedFacts.model_rename in KP.
 pose proof (push 3 V G _ I) as IP;unfold raise in IP;rewrite before_rename,property_rename in IP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply step;[apply under;exact MP|apply under;exact LP|apply under;exact KP|apply under;exact IP|apply here].
Defined.
Theorem read G V W R m T Z n t c u (M:derives G (super W R m Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (F:derives G (ArithmeticCheckerFacts.fact T (Succ V) (slot WeakTarget) [n;t;c;u])):derives G (reach W Z n t u).
Proof.
 assert (A:derives G (All (property V W T Z))).
 {apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;apply fact_bounded|].
 pose proof (renaming _ _ S M) as MM;rewrite ArithmeticSuperdevelopment.model_rename in MM.
 pose proof (renaming _ _ S L) as LL;unfold budget in LL;cbn [rename_formula] in LL;rewrite ArithmeticTermTowerBounds.iterate_rename in LL.
 pose proof (renaming _ _ S K) as KK;rewrite ArithmeticNormalizedFacts.model_rename in KK.
 apply all_intro,imp_intro;eapply at_certificate;[apply under;exact MM|apply under;exact LL|apply under;exact KK|].
 match goal with |-derives (?A::?K) ?Z=>replace Z with A;[apply here|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity] end. }
 pose proof (all_elim G _ c A) as H;rewrite property_inst in H;exact (use G WeakRead _ _ _ _ _ _ _ _ H F).
Qed.
End ArithmeticWeakSuperdevelopment.
Print Assumptions ArithmeticWeakSuperdevelopment.read.
