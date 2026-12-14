(** Actual subject and type replacement, target typing/normality and the
    old-classifier head-change condition. The output envelope B is separate
    from the worker model's carrier W; no closure of either bound is asserted. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.
Module ArithmeticTypedReplacementSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition target W T r n E t u:=fact T (Succ W)
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;t;u].
Definition head_change P r k C t A u:=Imp (Not (lambda t))
 (Imp (lambda u) (classified P r k C A)).
Definition point P Q W T r k C n D E t A u V:=And (target W T r n E t u)
 (And (target W T r n E A V) (And (typing Q n D u V)
 (And (ArithmeticHereditaryNormalSyntax.normal Q n u) (head_change P r k C t A u)))).
Definition result P Q B W T r k C n D E t A:=exists_block 2 B
 (point (up_parameters 2 P) (up_parameters 2 Q) (up 2 W) (up 2 T) (up 2 r) (up 2 k) (up 2 C)
 (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma target_bounded W T r n E t u : bounded (target W T r n E t u).
Proof. apply fact_bounded. Qed.
Lemma head_change_bounded P r k C t A u : bounded (head_change P r k C t A u).
Proof. apply bounded_imp;[apply bounded_imp;[apply lambda_bounded|constructor]|apply bounded_imp;[apply lambda_bounded|apply classified_bounded]]. Qed.
Lemma point_bounded P Q W T r k C n D E t A u V : bounded (point P Q W T r k C n D E t A u V).
Proof. apply bounded_and;[apply target_bounded|apply bounded_and;[apply target_bounded|apply bounded_and;[apply typing_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply head_change_bounded]]]]. Qed.
Lemma result_bounded P Q B W T r k C n D E t A : bounded (result P Q B W T r k C n D E t A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma target_rename W T r n E t u f : rename_formula f (target W T r n E t u)=target (rename_term f W) (rename_term f T) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold target;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma head_change_rename P r k C t A u f : rename_formula f (head_change P r k C t A u)=head_change (rename_parameters f P) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A) (rename_term f u).
Proof. unfold head_change,Not;cbn [rename_formula];rewrite !lambda_rename,classified_rename;reflexivity. Qed.
Lemma point_rename P Q W T r k C n D E t A u V f : rename_formula f (point P Q W T r k C n D E t A u V)=point (rename_parameters f P) (rename_parameters f Q) (rename_term f W) (rename_term f T) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f V).
Proof. unfold point;cbn [rename_formula];rewrite !target_rename,typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,head_change_rename;reflexivity. Qed.
Lemma result_rename P Q B W T r k C n D E t A f : rename_formula f (result P Q B W T r k C n D E t A)=result (rename_parameters f P) (rename_parameters f Q) (rename_term f B) (rename_term f W) (rename_term f T) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f A).
Proof. unfold result;rewrite block_rename,point_rename,!up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma target_subst W T r n E t u f : subst_formula f (target W T r n E t u)=target (subst_term f W) (subst_term f T) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold target;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma head_change_subst P r k C t A u f : subst_formula f (head_change P r k C t A u)=head_change (subst_parameters f P) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A) (subst_term f u).
Proof. unfold head_change,Not;cbn [subst_formula];rewrite !lambda_subst,classified_subst;reflexivity. Qed.
Lemma point_subst P Q W T r k C n D E t A u V f : subst_formula f (point P Q W T r k C n D E t A u V)=point (subst_parameters f P) (subst_parameters f Q) (subst_term f W) (subst_term f T) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f A) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite !target_subst,typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,head_change_subst;reflexivity. Qed.
Lemma result_subst P Q B W T r k C n D E t A f : subst_formula f (result P Q B W T r k C n D E t A)=result (subst_parameters f P) (subst_parameters f Q) (subst_term f B) (subst_term f W) (subst_term f T) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f A).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G P Q B W T r k C n D E t A u V
 (BU:derives G (Le u B)) (BV:derives G (Le V B))
 (HU:derives G (target W T r n E t u)) (HV:derives G (target W T r n E A V))
 (HT:derives G (typing Q n D u V)) (HN:derives G (ArithmeticHereditaryNormalSyntax.normal Q n u))
 (HH:derives G (head_change P r k C t A u)) : derives G (result P Q B W T r k C n D E t A).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>V|_=>u end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst,!parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact HU|apply and_intro;[exact HV|apply and_intro;[exact HT|apply and_intro;assumption]]].
Defined.
End ArithmeticTypedReplacementSyntax.
Print Assumptions ArithmeticTypedReplacementSyntax.introduce.
