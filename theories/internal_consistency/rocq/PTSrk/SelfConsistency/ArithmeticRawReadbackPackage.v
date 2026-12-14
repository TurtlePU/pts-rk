(** The actual raw replacement and its literal ReadN in three certified
    models. Retain the input-derived raw-output bound A separately from model
    and witness storage. Unused worker/count/list tables are not retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackSupportSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticRawReplacementProgram
 ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments ArithmeticOrderDeductions.
Module ArithmeticRawReadbackPackage.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Import ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition point B V Y A n E t v R T J x c:=And (model B R (Succ B))
 (And (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V))
 (And (ArithmeticRawReplacementProgram.model Y R (Succ B) J (Succ Y))
 (And (Le x A)
 (And (ArithmeticRawReplacementProgram.fact J (Succ Y) ArithmeticRawReplacementProgram.Replace [n;E;t;x])
 (And (fact R (Succ B) Scope [n;x])
 (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.ReadN [n;x;c;v])))))).
Lemma point_rename B V Y A n E t v R T J x c rho : rename_formula rho (point B V Y A n E t v R T J x c)=point (rename_term rho B) (rename_term rho V) (rename_term rho Y) (rename_term rho A) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho R) (rename_term rho T) (rename_term rho J) (rename_term rho x) (rename_term rho c).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,
 ArithmeticRawReplacementProgram.model_rename,ArithmeticRawReplacementProgram.fact_rename,
 fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma point_subst B V Y A n E t v R T J x c rho : subst_formula rho (point B V Y A n E t v R T J x c)=point (subst_term rho B) (subst_term rho V) (subst_term rho Y) (subst_term rho A) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v) (subst_term rho R) (subst_term rho T) (subst_term rho J) (subst_term rho x) (subst_term rho c).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [subst_formula];
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticNeutralTraceSetup.normalized_subst,
 ArithmeticRawReplacementProgram.model_subst,ArithmeticRawReplacementProgram.fact_subst,!fact_subst;reflexivity. Qed.
Definition package K B V Y A n E t v:=exists_block 5 K
 (point (up 5 B) (up 5 V) (up 5 Y) (up 5 A) (up 5 n) (up 5 E) (up 5 t) (up 5 v)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename K B V Y A n E t v rho : rename_formula rho (package K B V Y A n E t v)=package (rename_term rho K) (rename_term rho B) (rename_term rho V) (rename_term rho Y) (rename_term rho A) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma package_subst K B V Y A n E t v rho : subst_formula rho (package K B V Y A n E t v)=package (subst_term rho K) (subst_term rho B) (subst_term rho V) (subst_term rho Y) (subst_term rho A) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Definition introduce G K B V Y A n E t v R T J x c
 (BR:derives G (Le R K)) (BT:derives G (Le T K)) (BJ:derives G (Le J K))
 (BA:derives G (Le A K)) (BV:derives G (Le V K))
 (HP:derives G (point B V Y A n E t v R T J x c)) : derives G (package K B V Y A n E t v).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _
  (fun i=>match i with 0=>c|1=>x|2=>J|3=>T|_=>R end)).
 - intros [|[|[|[|[|i]]]]] Hi;try lia.
   + eapply transitive;[|exact BV].
     pose proof HP as HR;do 6 apply and_right in HR.
     apply ArithmeticDiscreteOrder.reflects;
     exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;x;c;v] 2 HR).
   + eapply transitive;[|exact BA].
     pose proof HP as HR;do 3 apply and_right in HR;eapply and_left;exact HR.
   + exact BJ.
   + exact BT.
   + exact BR.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
End ArithmeticRawReadbackPackage.
Print Assumptions ArithmeticRawReadbackPackage.introduce.
