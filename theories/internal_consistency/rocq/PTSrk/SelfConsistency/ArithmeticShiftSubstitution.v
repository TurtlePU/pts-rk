(** Ordered annotated Shift/Substitute interchange in actual EA. All
    source induction and binder-link construction are discharged. Original
    facts retain their source carrier throughout the recursive proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticBinaryConstructors ArithmeticSubstitutionVariableCases ArithmeticInterchangeCarrier ArithmeticInterchangeSyntax
  ArithmeticInterchangeLeafSteps ArithmeticInterchangeNodeSteps.
Module ArithmeticShiftSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticInterchangeSyntax.ArithmeticInterchangeSyntax.
Definition point_step G B S W T j k u v t s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W))
  (HP:derives G (before (property B S (Succ B) T (Succ W)) t)) (HK:derives G (Le j k))
  (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticInterchangeCarrier.lift_fact G B W S T Substitute [j;u;t;s] HC MS MT HS) as HST.
  pose proof (ArithmeticInterchangeCarrier.lift_fact G B W S T Shift [k;s;x] HC MS MT HX) as HXT.
  pose proof (ArithmeticInterchangeCarrier.lift_fact G B W S T Shift [Succ k;t;h] HC MS MT HH) as HHT.
  pose proof (ArithmeticInterchangeCarrier.lift_fact G B W S T Substitute [j;v;h;y] HC MS MT HY) as HYT.
  eapply checker;[|exact MS|eapply and_left;exact HS|eapply and_right;exact HS].
  change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
    G B S (Succ B) (invoke Substitute [j;u;t;s]) (Eq x y)).
  split;[exact (ArithmeticInterchangeLeafSteps.sort_step G B S W T j k u v t s x h y MT HST HXT HHT HYT)|].
  split;[exact (ArithmeticInterchangeLeafSteps.variable_step G Below B S W T j k u v t s x h y MS MT HC HK HV HST HXT HHT HYT)|].
  split;[exact (ArithmeticInterchangeLeafSteps.variable_step G Selected B S W T j k u v t s x h y MS MT HC HK HV HST HXT HHT HYT)|].
  split;[exact (ArithmeticInterchangeLeafSteps.variable_step G Above B S W T j k u v t s x h y MS MT HC HK HV HST HXT HHT HYT)|].
  split;[exact (ArithmeticInterchangeNodeSteps.node_step G PiNode B S W T j k u v t s x h y MS MT HC HP HK HS HX HV HH HY)|].
  split;[exact (ArithmeticInterchangeNodeSteps.node_step G LamNode B S W T j k u v t s x h y MS MT HC HP HK HS HX HV HH HY)|].
  split;[exact (ArithmeticInterchangeNodeSteps.node_step G AppNode B S W T j k u v t s x h y MS MT HC HP HK HS HX HV HH HY)|exact tt].
Defined.
Definition at_step G B S W T t (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W))
  (HP:derives G (before (property B S (Succ B) T (Succ W)) t)) :
  derives G (at_code B S (Succ B) T (Succ W) t).
Proof.
  pose proof (push 8 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 8 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 8 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push 8 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PMS|relax PMT|relax PHC|relax PHP|apply under,under,under,under,under,here|
    apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_commute G B S W T (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) : derives G (All (property B S (Succ B) T (Succ W))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS.
  pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT.
  pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B S (Succ B) T (Succ W))) end.
  apply here.
Defined.
Definition interchange G B S W T j k u v t s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (all_elim G _ t (all_commute G B S W T MS MT HC)) as HP;rewrite property_inst in HP.
  eapply use_at;[exact HP|exact HK|exact HS|exact HX|exact HV|exact HH|exact HY].
Defined.
Definition original_square G B S W T j k u v t s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact S (Succ B) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  eapply interchange;[exact MS|exact MT|exact HC|exact HK|exact HS|exact HX| |exact HH|exact HY].
  exact (ArithmeticInterchangeCarrier.lift_fact G B W S T Shift [k;u;v] HC MS MT HV).
Defined.
End ArithmeticShiftSubstitution.
Print Assumptions ArithmeticShiftSubstitution.all_commute.
Print Assumptions ArithmeticShiftSubstitution.interchange.
Print Assumptions ArithmeticShiftSubstitution.original_square.
