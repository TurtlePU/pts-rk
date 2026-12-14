(** Constructive ordered insertion completion for the ORIGINAL annotated Shift relation.
    Every recursive premise is discharged by bounded source-code induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticBinaryConstructors ArithmeticShiftCompletionSyntax ArithmeticShiftCompletionSteps.
Module ArithmeticShiftCompletion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticShiftCompletionSyntax.ArithmeticShiftCompletionSyntax ArithmeticShiftCompletionSteps.ArithmeticShiftCompletionSteps.
Definition point_step G W T j k t a b u (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) t)) (HK:derives G (Le k j))
  (H1:derives G (fact T (Succ W) Shift [j;t;a])) (H2:derives G (fact T (Succ W) Shift [k;a;u]))
  (H3:derives G (fact T (Succ W) Shift [k;t;b])) (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  eapply checker;[|exact HM|eapply and_left;exact H1|eapply and_right;exact H1].
  change (branches [shift_sort;shift_below;shift_above;shift_binder TPi;shift_binder TLam;shift_application]
    G W T (Succ W) (invoke Shift [j;t;a]) (fact T (Succ W) Shift [Succ j;b;u])).
  split;[exact (sort_step G W T j k t a b u HM HK H1 H2 H3 HB)|].
  split;[exact (variable_step G shift_below (unary TVar (Var 1)) W T j k t a b u
    eq_refl eq_refl ltac:(cbn;lia) HM HK H1 H2 H3 HB)|].
  split;[exact (variable_step G shift_above (unary TVar (Var 3)) W T j k t a b u
    eq_refl eq_refl ltac:(cbn;lia) HM HK H1 H2 H3 HB)|].
  split;[exact (node_step G PiNode W T j k t a b u HP HM HK H1 H2 H3 HB)|].
  split;[exact (node_step G LamNode W T j k t a b u HP HM HK H1 H2 H3 HB)|].
  split;[exact (node_step G AppNode W T j k t a b u HP HM HK H1 H2 H3 HB)|exact tt].
Defined.
Definition at_step G W T t (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) t)) : derives G (at_code W T (Succ W) t).
Proof.
  pose proof (push 5 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply under,under,under,under,here|
    apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_complete G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T (Succ W))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T (Succ W))) end.
  apply here.
Defined.
Definition shift_complete G W T j k t a b u (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (H1:derives G (fact T (Succ W) Shift [j;t;a]))
  (H2:derives G (fact T (Succ W) Shift [k;a;u])) (H3:derives G (fact T (Succ W) Shift [k;t;b]))
  (HB:derives G (Le (invoke Shift [Succ j;b;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;b;u]).
Proof.
  pose proof (all_elim G _ t (all_complete G W T HM)) as HP;rewrite property_inst in HP.
  eapply use_at;[exact HP|exact HK|exact H1|exact H2|exact H3|exact HB].
Defined.
End ArithmeticShiftCompletion.
Print Assumptions ArithmeticShiftCompletion.all_complete.
Print Assumptions ArithmeticShiftCompletion.shift_complete.
