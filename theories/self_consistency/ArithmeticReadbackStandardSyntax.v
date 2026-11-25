(** Bounded certificate induction for original readback-to-standard witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardOutput.
Module ArithmeticReadbackStandardSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters
 ArithmeticReadbackStandardOutput.ArithmeticReadbackStandardOutput.
Definition readback P normal n t d u:=fact (source_table P) (Succ (source_bound P))
 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u].
Definition inputs P n t d u:=And (Le n (source_bound P)) (And (Le t (source_bound P))
 (And (Le d (source_bound P)) (Le u (source_bound P)))).
Lemma readback_bounded P normal n t d u : bounded (readback P normal n t d u).
Proof. apply fact_bounded. Qed.
Lemma readback_rename P normal n t d u f : rename_formula f (readback P normal n t d u)=
 readback (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold readback;rewrite fact_rename;reflexivity. Qed.
Lemma readback_subst P normal n t d u f : subst_formula f (readback P normal n t d u)=
 readback (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold readback;rewrite fact_subst;reflexivity. Qed.
Lemma inputs_bounded P n t d u : bounded (inputs P n t d u).
Proof. repeat constructor. Qed.
Lemma inputs_rename P n t d u f : rename_formula f (inputs P n t d u)=
 inputs (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. reflexivity. Qed.
Lemma inputs_subst P n t d u f : subst_formula f (inputs P n t d u)=
 inputs (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. reflexivity. Qed.
Definition input_context G P n t d u (HI:derives G (inputs P n t d u)) : derives G (Le n (source_bound P)).
Proof. eapply and_left;exact HI. Defined.
Definition input_term G P n t d u (HI:derives G (inputs P n t d u)) : derives G (Le t (source_bound P)).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition input_certificate G P n t d u (HI:derives G (inputs P n t d u)) : derives G (Le d (source_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HI. Defined.
Definition input_target G P n t d u (HI:derives G (inputs P n t d u)) : derives G (Le u (source_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition input_fields G P normal n t d u (HF:derives G (readback P normal n t d u)) : derives G (inputs P n t d u).
Proof.
 apply and_intro;[|apply and_intro;[|apply and_intro]];apply reflects;
 first [exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 0 HF)|
 exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 1 HF)|
 exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 2 HF)|
 exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot (ArithmeticReadbackFunctionSyntax.op normal)) [n;t;d;u] 3 HF)].
Defined.
Definition inputs_equal G P n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HI:derives G (inputs P n t d u)) : derives G (inputs P k s c v).
Proof.
 apply and_intro;[eapply left_equality;[exact EN|exact (input_context G P n t d u HI)]|].
 apply and_intro;[eapply left_equality;[exact ET|exact (input_term G P n t d u HI)]|].
 apply and_intro;[eapply left_equality;[exact ED|exact (input_certificate G P n t d u HI)]|].
 eapply left_equality;[exact EU|exact (input_target G P n t d u HI)].
Defined.
Definition point normal P n t d u:=Imp (readback P normal n t d u) (result P normal n t d u).
Definition one_at normal P d:=alls 3 (source_bound P) (point normal (up_parameters 3 P) (Var 2) (Var 1) (up 3 d) (Var 0)).
Definition both_at P d:=And (one_at true P d) (one_at false P d).
Definition property P:=both_at (rename_parameters S P) (Var 0).
Lemma point_bounded normal P n t d u : bounded (point normal P n t d u).
Proof. apply bounded_imp;[apply readback_bounded|apply result_bounded]. Qed.
Lemma one_bounded normal P d : bounded (one_at normal P d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma both_bounded P d : bounded (both_at P d).
Proof. apply bounded_and;apply one_bounded. Qed.
Lemma point_rename normal P n t d u f : rename_formula f (point normal P n t d u)=
 point normal (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite readback_rename,result_rename;reflexivity. Qed.
Lemma point_subst normal P n t d u f : subst_formula f (point normal P n t d u)=
 point normal (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite readback_subst,result_subst;reflexivity. Qed.
Lemma one_rename normal P d f : rename_formula f (one_at normal P d)=one_at normal (rename_parameters f P) (rename_term f d).
Proof. unfold one_at;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma one_subst normal P d f : subst_formula f (one_at normal P d)=one_at normal (subst_parameters f P) (subst_term f d).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma both_rename P d f : rename_formula f (both_at P d)=both_at (rename_parameters f P) (rename_term f d).
Proof. unfold both_at;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma both_subst P d f : subst_formula f (both_at P d)=both_at (subst_parameters f P) (subst_term f d).
Proof. unfold both_at;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst P d : inst d (property P)=both_at P d.
Proof. unfold property,inst;rewrite both_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite both_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_one G normal P n t d u (HA:derives G (one_at normal P d)) (HF:derives G (readback P normal n t d u)) :
 derives G (result P normal n t d u).
Proof.
 pose (a:=fun z=>match z with 0=>u|1=>t|_=>n end).
 pose proof (input_fields G P normal n t d u HF) as HI.
 assert (HB:forall z,z<3->derives G (Le (a z) (source_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;
   [exact (input_target G P n t d u HI)|exact (input_term G P n t d u HI)|exact (input_context G P n t d u HI)]. }
 pose proof (assigned 3 G (source_bound P) _ a HB HA) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_one G normal P d a (HP:derives G (before (property P) d)) (HA:derives G (Le (Succ a) d)) : derives G (one_at normal P a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;destruct normal;[eapply and_left|eapply and_right];exact H. Defined.
End ArithmeticReadbackStandardSyntax.
Print Assumptions ArithmeticReadbackStandardSyntax.input_fields.
Print Assumptions ArithmeticReadbackStandardSyntax.use_one.
