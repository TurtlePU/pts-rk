(** Recover an actual child numeral at a supplied positive doubled value.
    The witness is extracted from the original finite model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticPositiveCases ArithmeticBinaryValueLaws ArithmeticArgumentPruning.
Module ArithmeticPositiveDigitView.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticPositiveCases.ArithmeticPositiveCases.
Lemma constructor_subst odd x f : subst_term f (constructor odd x)=constructor odd (subst_term f x).
Proof. destruct odd;reflexivity. Qed.
Definition body odd W T x n a:=And (Eq x (constructor odd a)) (fact T (Succ W) Positive [a;n]).
Definition view odd W T x n:=BEx W
 (body odd (shift_term W) (shift_term T) (shift_term x) (shift_term n) (Var 0)).
Lemma body_rename odd W T x n a f : rename_formula f (body odd W T x n a)=
 body odd (rename_term f W) (rename_term f T) (rename_term f x) (rename_term f n) (rename_term f a).
Proof. unfold body;cbn [rename_formula];rewrite constructor_rename,fact_rename;reflexivity. Qed.
Lemma body_subst odd W T x n a f : subst_formula f (body odd W T x n a)=
 body odd (subst_term f W) (subst_term f T) (subst_term f x) (subst_term f n) (subst_term f a).
Proof. unfold body;cbn [subst_formula];rewrite constructor_subst,fact_subst;reflexivity. Qed.
Lemma view_rename odd W T x n f : rename_formula f (view odd W T x n)=
 view odd (rename_term f W) (rename_term f T) (rename_term f x) (rename_term f n).
Proof. unfold view,BEx;cbn [rename_formula];rewrite body_rename,!rename_shift;reflexivity. Qed.
Lemma view_subst odd W T x n f : subst_formula f (view odd W T x n)=
 view odd (subst_term f W) (subst_term f T) (subst_term f x) (subst_term f n).
Proof. unfold view,BEx;cbn [subst_formula];rewrite body_subst,!lift_shift;reflexivity. Qed.
Definition introduce G odd W T x n a (HB:derives G (Le a W))
 (HE:derives G (Eq x (constructor odd a))) (HF:derives G (fact T (Succ W) Positive [a;n])) :
 derives G (view odd W T x n).
Proof.
 unfold view,BEx;eapply ex_intro with (t:=a).
 unfold inst;cbn [subst_formula];rewrite body_subst,!instantiate_shift_term;cbn [subst_term].
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition one_branch G odd W T x n (HN:derives G (Le (Succ Zero) n)) :
 branch positive_one G W T (Succ W) (invoke Positive [x;value odd n]) (view odd W T x n).
Proof.
 unfold branch;rewrite raise_zero;apply false_elim.
 eapply ArithmeticBinaryValueLaws.digit_not_one;[apply under;exact HN|].
 apply symmetry;eapply second_argument;eapply one_head;apply here.
Defined.
Definition different_branch G odd other W T x n (HD:other<>odd) :
 branch (digit_clause other) G W T (Succ W) (invoke Positive [x;value odd n]) (view odd W T x n).
Proof.
 unfold branch;rewrite locals;apply false_elim.
 match goal with |-derives ?C _=>pose proof (digit_head C other T (Succ W) x (value odd n) (here _ _)) as HE end.
 rewrite value_up in HE;eapply ArithmeticBinaryValueLaws.digit_disjoint;[exact HD|eapply second_argument;exact HE].
Defined.
Definition same_branch G odd W T x n :
 branch (digit_clause odd) G W T (Succ W) (invoke Positive [x;value odd n]) (view odd W T x n).
Proof.
 unfold branch;rewrite locals;unfold raise;rewrite view_rename.
 match goal with |-derives ?C _=>
 pose proof (digit_head C odd T (Succ W) x (value odd n) (here _ _)) as HE;
 pose proof (digit_fact C odd T (Succ W) (invoke Positive [x;value odd n]) (here _ _)) as HF end.
 rewrite value_up in HE.
 eapply introduce with (a:=Var 0).
 - apply under,variable_bound;lia.
 - apply symmetry;eapply first_argument;exact HE.
 - eapply two_equal;[apply eq_reflexivity|eapply ArithmeticBinaryValueLaws.digit_cancel;eapply second_argument;exact HE|exact HF].
Defined.
Definition recover G odd W T x n (HM:derives G (model W T (Succ W)))
 (HN:derives G (Le (Succ Zero) n)) (HF:derives G (fact T (Succ W) Positive [x;value odd n])) :
 derives G (view odd W T x n).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [positive_one;positive_even;positive_odd] G W T (Succ W)
 (invoke Positive [x;value odd n]) (view odd W T x n)).
 split;[apply one_branch;exact HN|].
 split;[destruct odd;[exact (different_branch G true false W T x n ltac:(discriminate))|exact (same_branch G false W T x n)]|].
 split;[destruct odd;[exact (same_branch G true W T x n)|exact (different_branch G false true W T x n ltac:(discriminate))]|exact tt].
Defined.
End ArithmeticPositiveDigitView.
Print Assumptions ArithmeticPositiveDigitView.recover.
