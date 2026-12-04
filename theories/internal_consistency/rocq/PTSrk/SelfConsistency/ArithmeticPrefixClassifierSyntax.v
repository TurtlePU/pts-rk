(** Source rank classifiers retain their fixed origin derivation and
    direct offset, independently of any intermediate typing-model size. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticArgumentPruning ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticFixedOriginSyntax.
Module ArithmeticPrefixClassifierSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin.
Definition point P r m C d A a av B:=And (fact (src_original P) (Succ (src_bound P)) Natural [a;av])
 (And (Le av r) (And (origin P m C B (unary TSort a)) (offset P Zero d B A))).
Definition entry P r m C d A:=exists_block 3 (src_bound P)
 (point (up_parameters 3 P) (up 3 r) (up 3 m) (up 3 C) (up 3 d) (up 3 A) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P r m C d A a av B : bounded (point P r m C d A a av B).
Proof. unfold point;apply bounded_and;[apply fact_bounded|apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]]. Qed.
Lemma entry_bounded P r m C d A : bounded (entry P r m C d A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P r m C d A a av B f : rename_formula f (point P r m C d A a av B)=
 point (rename_parameters f P) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f d)
 (rename_term f A) (rename_term f a) (rename_term f av) (rename_term f B).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,origin_rename,offset_rename,unary_rename;reflexivity. Qed.
Lemma point_subst P r m C d A a av B f : subst_formula f (point P r m C d A a av B)=
 point (subst_parameters f P) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f d)
 (subst_term f A) (subst_term f a) (subst_term f av) (subst_term f B).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticFixedOriginSyntax.origin_subst,offset_subst;reflexivity. Qed.
Lemma entry_rename P r m C d A f : rename_formula f (entry P r m C d A)=
 entry (rename_parameters f P) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f d) (rename_term f A).
Proof. unfold entry;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma entry_subst P r m C d A f : subst_formula f (entry P r m C d A)=
 entry (subst_parameters f P) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f d) (subst_term f A).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G P r m C d A a av B (HP:derives G (point P r m C d A a av B)) :
 derives G (entry P r m C d A).
Proof.
 pose proof (and_left _ _ _ HP) as HN;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HT.
 unfold entry;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun j=>match j with 0=>B|1=>av|_=>a end)).
 - intros [|[|[|j]]] Hj;try lia;apply reflects;
   [exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [m;C;B;unary TSort a] 2 HT)|
    exact (field_bound G _ _ Natural [a;av] 1 HN)|exact (field_bound G _ _ Natural [a;av] 0 HN)].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];exact HP.
Defined.
End ArithmeticPrefixClassifierSyntax.
Print Assumptions ArithmeticPrefixClassifierSyntax.introduce.
