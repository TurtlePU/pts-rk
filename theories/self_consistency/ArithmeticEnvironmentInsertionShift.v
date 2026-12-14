(** Complete bounded induction preserves literal environment insertion
    under arbitrary accepted shifts of both environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftCases ArithmeticEnvironmentInsertionProgram.
Module ArithmeticEnvironmentInsertionShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax.ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftCases.ArithmeticInsertionShiftCases.
Definition point_step G B W R T V I Y J E k F X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HP:derives G (before (property W T V I Y J) E))
  (HK:derives G (Le k W)) (HI:derives G (inserted I (Succ V) k E F))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  derives G (inserted J (Succ Y) k X Z).
Proof.
  eapply ArithmeticEnvironmentInsertionProgram.cases;[|exact MI|exact HI].
  split;[exact (base_branch G B W R T V I Y J k E F X Z MR MT MJ HC HX HZ)|].
  split;[exact (node_branch G B W R T V I Y J k E F X Z MR MT MJ HC HK HP HX HZ)|exact tt].
Defined.
Definition at_step G B W R T V I Y J E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HP:derives G (before (property W T V I Y J) E)) : derives G (at_code W T V I Y J E).
Proof.
  pose proof (push 4 W G _ MR) as PMR;unfold raise in PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (push 4 W G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 4 W G _ MI) as PMI;unfold raise in PMI;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMI.
  pose proof (push 4 W G _ MJ) as PMJ;unfold raise in PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (push 4 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 4 W G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PMR|relax PMT|relax PMI|relax PMJ|relax PHC|relax PHP| |
    apply under,under,here|apply under,here|apply here].
  apply under,under,under;exact (variable_bound 4 W G 3 ltac:(lia)).
Defined.
Definition all_shifts G B W R T V I Y J
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) : derives G (All (property W T V I Y J)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (renaming _ _ S MT) as PMT;rewrite model_rename in PMT.
  pose proof (renaming _ _ S MI) as PMI;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMI.
  pose proof (renaming _ _ S MJ) as PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (renaming _ _ S HC) as PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  apply all_intro,imp_intro;eapply at_step;[relax PMR|relax PMT|relax PMI|relax PMJ|relax PHC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T V I Y J)) end.
  apply here.
Defined.
Definition shift_transport G B W R T V I Y J E k F X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HK:derives G (Le k W)) (HI:derives G (inserted I (Succ V) k E F))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  derives G (inserted J (Succ Y) k X Z).
Proof.
  pose proof (all_elim G _ E (all_shifts G B W R T V I Y J MR MT MI MJ HC)) as HP;rewrite property_inst in HP.
  exact (use_at G W T V I Y J E k F X Z HP HK HI HX HZ).
Defined.
End ArithmeticEnvironmentInsertionShift.
Print Assumptions ArithmeticEnvironmentInsertionShift.all_shifts.
Print Assumptions ArithmeticEnvironmentInsertionShift.shift_transport.
