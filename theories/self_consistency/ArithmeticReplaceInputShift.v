(** Complete input-shift coherence for accepted original hereditary replacement.
    Strong code induction checks all five constructors, including annotations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticHereditaryFacts
  ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax ArithmeticReplaceShiftBranches.
Module ArithmeticReplaceInputShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticReplaceShiftSetup.ArithmeticReplaceShiftSetup ArithmeticReplaceShiftSyntax.ArithmeticReplaceShiftSyntax
  ArithmeticReplaceShiftBranches.ArithmeticReplaceShiftBranches.
Definition point_step G P t r n E u k F s v (HM:derives G (conditions P))
  (HP:derives G (before (property P) t))
  (HR:derives G (replace P r n E t u)) (HS:derives G (shifted P k t s))
  (HI:derives G (inserted P k E F)) (HT:derives G (replace P r n F s v)) : derives G (Eq u v).
Proof.
  eapply ArithmeticHereditaryFacts.cases;[|exact (worker_model G P HM)|exact HR].
  split;[exact (sort_branch G P r n E t u k F s v HM HS HI HT)|].
  split;[exact (variable_branch G P r n E t u k F s v HM HS HI HT)|].
  split;[exact (binder_branch G P false r n E t u k F s v HM HP HS HI HT)|].
  split;[exact (binder_branch G P true r n E t u k F s v HM HP HS HI HT)|].
  split;[exact (application_branch G P r n E t u k F s v HM HP HS HI HT)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P))
  (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 8 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro.
  eapply (point_step _ (up_parameters 8 P));[relax PM|relax PP|apply under,under,under,here|
    apply under,under,here|apply under,here|apply here].
Defined.
Definition all_coherence G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end.
  apply here.
Defined.
Definition input_shift G P t r n E u k F s v (HM:derives G (conditions P))
  (HR:derives G (replace P r n E t u)) (HS:derives G (shifted P k t s))
  (HI:derives G (inserted P k E F)) (HT:derives G (replace P r n F s v)) : derives G (Eq u v).
Proof.
  pose proof (all_elim G _ t (all_coherence G P HM)) as HP;rewrite property_inst in HP.
  exact (use_at G P t r n E u k F s v HM HP HR HS HI HT).
Defined.
Definition universal : derives []
  (All (All (All (All (All (All (All (All
    (let P:=ReplaceShiftParameters (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in
     Imp (conditions P) (All (property P))))))))))).
Proof. do 8 apply all_intro;apply imp_intro,all_coherence,here. Defined.
End ArithmeticReplaceInputShift.
Print Assumptions ArithmeticReplaceInputShift.all_coherence.
Print Assumptions ArithmeticReplaceInputShift.input_shift.
Print Assumptions ArithmeticReplaceInputShift.universal.
