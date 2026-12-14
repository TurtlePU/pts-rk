(** Total bounded construction of ORIGINAL annotated Shift from an actual
    original Scope fact. Every recursive hypothesis and output bound is
    discharged inside EA; one fixed larger model suffices for the whole tree. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticBinaryConstructors ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotalitySyntax ArithmeticShiftTotalitySteps.
Module ArithmeticShiftTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax.ArithmeticShiftOutputSyntax
  ArithmeticShiftTotalitySyntax.ArithmeticShiftTotalitySyntax ArithmeticShiftTotalitySteps.ArithmeticShiftTotalitySteps.
Definition point_step G B S W T n k t (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property B S W T) t)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;t])) : derives G (certificate W T n k t).
Proof.
  eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application]
    G B S (Succ B) (invoke Scope [n;t]) (certificate W T n k t)).
  split;[exact (leaf_step G false B S W T n k t MS MT HC HK HF)|].
  split;[exact (leaf_step G true B S W T n k t MS MT HC HK HF)|].
  split;[exact (node_step G PiNode B S W T n k t MS MT HC HP HK HF)|].
  split;[exact (node_step G LamNode B S W T n k t MS MT HC HP HK HF)|].
  split;[exact (node_step G AppNode B S W T n k t MS MT HC HP HK HF)|exact tt].
Defined.
Definition at_step G B S W T t (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property B S W T) t)) : derives G (at_code B S W T t).
Proof.
  pose proof (push 2 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 2 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 2 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PMS|relax PMT|relax PHC|relax PHP|apply under,here|apply here].
Defined.
Definition all_total G B S W T (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) : derives G (All (property B S W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS.
  pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT.
  pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B S W T)) end.
  apply here.
Defined.
Definition shift_total G B S W T n k t (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n)) (HF:derives G (fact S (Succ B) Scope [n;t])) :
  derives G (certificate W T n k t).
Proof.
  pose proof (all_elim G _ t (all_total G B S W T MS MT HC)) as HP;rewrite property_inst in HP.
  exact (use_at G B S W T n k t HP HK HF).
Defined.
End ArithmeticShiftTotality.
Print Assumptions ArithmeticShiftTotality.all_total.
Print Assumptions ArithmeticShiftTotality.shift_total.
