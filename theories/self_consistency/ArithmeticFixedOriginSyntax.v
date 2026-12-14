(** A bounded entry retains its fixed origin derivation and two direct
    offsets. The current helper typing table is absent from this invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin.
Module ArithmeticFixedOriginSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin.
Definition point P m D d u V t A:=And (origin P m D t A)
 (And (offset P Zero d t u) (offset P Zero d A V)).
Definition entry P m D d u V:=exists_block 2 (src_bound P)
 (point (up_parameters 2 P) (up 2 m) (up 2 D) (up 2 d) (up 2 u) (up 2 V) (Var 1) (Var 0)).
Lemma origin_subst P m D t A f : subst_formula f (origin P m D t A)=
 origin (subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold origin;rewrite fact_subst;reflexivity. Qed.
Lemma point_bounded P m D d u V t A : bounded (point P m D d u V t A).
Proof. unfold point;apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma entry_bounded P m D d u V : bounded (entry P m D d u V).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P m D d u V t A f : rename_formula f (point P m D d u V t A)=
 point (rename_parameters f P) (rename_term f m) (rename_term f D) (rename_term f d)
 (rename_term f u) (rename_term f V) (rename_term f t) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite origin_rename,!offset_rename;reflexivity. Qed.
Lemma point_subst P m D d u V t A f : subst_formula f (point P m D d u V t A)=
 point (subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f d)
 (subst_term f u) (subst_term f V) (subst_term f t) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite origin_subst,!offset_subst;reflexivity. Qed.
Lemma entry_rename P m D d u V f : rename_formula f (entry P m D d u V)=
 entry (rename_parameters f P) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold entry;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma entry_subst P m D d u V f : subst_formula f (entry P m D d u V)=
 entry (subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f u) (subst_term f V).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G P m D d u V t A (HP:derives G (point P m D d u V t A)) :
 derives G (entry P m D d u V).
Proof.
 pose proof (and_left _ _ _ HP) as HT.
 unfold entry;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>A|_=>t end)).
 - intros [|[|j]] Hj;try lia;apply reflects;
   [exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [m;D;t;A] 3 HT)|
    exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [m;D;t;A] 2 HT)].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];exact HP.
Defined.
End ArithmeticFixedOriginSyntax.
Print Assumptions ArithmeticFixedOriginSyntax.introduce.
