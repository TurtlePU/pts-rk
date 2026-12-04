(** Simultaneous insertion of an input variable and renaming of output values.
    This is the second component of the same four-clause finite map graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticEnvironmentMapProgram.
Module ArithmeticEnvironmentAlignmentProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query:=ArithmeticEnvironmentMapProgram.alignment_query.
Definition base_rule:=ArithmeticEnvironmentMapProgram.alignment_base.
Definition step_rule:=ArithmeticEnvironmentMapProgram.alignment_step.
Definition selected:=[base_rule;step_rule].
Definition model:=ArithmeticEnvironmentMapProgram.model.
Definition fact T n j k E F:=ArithmeticCheckerFacts.fact T n Lookup [j;k;E;F].
Definition selection : plan Lookup ArithmeticEnvironmentMapProgram.program selected.
Proof. eapply discard;[reflexivity|discriminate|];eapply discard;[reflexivity|discriminate|];apply keep,keep,done. Defined.
Lemma query_rename j k E F f : rename_term f (query j k E F)=query (rename_term f j) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold query,ArithmeticEnvironmentMapProgram.alignment_query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst j k E F s : subst_term s (query j k E F)=query (subst_term s j) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. reflexivity. Qed.
Lemma fact_rename T n j k E F f : rename_formula f (fact T n j k E F)=
 fact (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T n j k E F s : subst_formula s (fact T n j k E F)=
 fact (subst_term s T) (subst_term s n) (subst_term s j) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T n j k E F : bounded (fact T n j k E F).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G V R m T n j k E F A
 (D:branches selected G V R m T n (query j k E F) A)
 (HM:derives G (model V R m T n)) (HF:derives G (fact T n j k E F)) : derives G A.
Proof. eapply run;[exact D|];eapply prune;[apply selection|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
End ArithmeticEnvironmentAlignmentProgram.
Print Assumptions ArithmeticEnvironmentAlignmentProgram.selection.
Print Assumptions ArithmeticEnvironmentAlignmentProgram.cases.
