(** Total bounded construction of auxiliary offset renaming from an actual
    original Scope fact. Recursive calls reuse one fixed carrier; no original
    Shift or hereditary-worker transport theorem is asserted here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotalitySyntax ArithmeticOffsetShiftTotalitySteps.
Module ArithmeticOffsetShiftTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftOutputSyntax.ArithmeticOffsetShiftOutputSyntax
  ArithmeticOffsetShiftTotalitySyntax.ArithmeticOffsetShiftTotalitySyntax ArithmeticOffsetShiftTotalitySteps.ArithmeticOffsetShiftTotalitySteps.
Definition point_step G B S W R T d n k t (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HP:derives G (before (property B S W T d) t)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;t])) : derives G (certificate W T d n k t).
Proof.
  eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application]
    G B S (Succ B) (invoke Scope [n;t]) (certificate W T d n k t)).
  split;[exact (leaf_step G false B S W R T d n k t MS MR MT HC HD HK HF)|].
  split;[exact (leaf_step G true B S W R T d n k t MS MR MT HC HD HK HF)|].
  split;[exact (node_step G PiNode B S W R T d n k t MS MR MT HC HD HP HK HF)|].
  split;[exact (node_step G LamNode B S W R T d n k t MS MR MT HC HD HP HK HF)|].
  split;[exact (node_step G AppNode B S W R T d n k t MS MR MT HC HD HP HK HF)|exact tt].
Defined.
Definition at_step G B S W R T d t (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HP:derives G (before (property B S W T d) t)) : derives G (at_code B S W T d t).
Proof.
  pose proof (push 2 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 2 B G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR.
  pose proof (push 2 B G _ MT) as PMT;unfold raise in PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT.
  pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 2 B G _ HD) as PHD.
  pose proof (push 2 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PMS|relax PMR|relax PMT|relax PHC|relax PHD|relax PHP|apply under,here|apply here].
Defined.
Definition all_total G B S W R T d (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) : derives G (All (property B S W T d)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS.
  pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR.
  pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT.
  pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (renaming _ _ Datatypes.S HD) as PHD.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PMS|apply under;exact PMR|apply under;exact PMT|apply under;exact PHC|apply under;exact PHD|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B S W T d)) end.
  apply here.
Defined.
Definition shift_total G B S W R T d n k t (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W))) (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n)) (HF:derives G (fact S (Succ B) Scope [n;t])) :
  derives G (certificate W T d n k t).
Proof.
  pose proof (all_elim G _ t (all_total G B S W R T d MS MR MT HC HD)) as HP;rewrite property_inst in HP.
  exact (use_at G B S W T d n k t HP HK HF).
Defined.
End ArithmeticOffsetShiftTotality.
Print Assumptions ArithmeticOffsetShiftTotality.all_total.
Print Assumptions ArithmeticOffsetShiftTotality.shift_total.
