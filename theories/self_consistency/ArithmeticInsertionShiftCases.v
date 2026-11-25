(** Both insertion clauses preserve insertion under actual EnvShift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticClauseArguments ArithmeticHornCases ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftValues ArithmeticInsertionShiftNodes ArithmeticEnvironmentInsertionProgram.
Module ArithmeticInsertionShiftCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticHornCases.ArithmeticHornCases ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax.ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftValues.ArithmeticInsertionShiftValues ArithmeticInsertionShiftNodes.ArithmeticInsertionShiftNodes.
Definition base_branch G B W R T V I Y J k E F X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  branch ArithmeticEnvironmentInsertionProgram.base_clause G V I (Succ V) (ArithmeticEnvironmentInsertionProgram.query k E F) (inserted J (Succ Y) k X Z).
Proof.
  pose proof (push 2 V G _ MR) as PMR;unfold raise in PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (push 2 V G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 2 V G _ MJ) as PMJ;unfold raise in PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (push 2 V G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 2 V G _ HX) as PHX;unfold raise in PHX;unfold shift in PHX;rewrite ArithmeticCheckerFacts.fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 2 V G _ HZ) as PHZ;unfold raise in PHZ;unfold shift in PHZ;rewrite ArithmeticCheckerFacts.fact_rename in PHZ;cbn [map] in PHZ.
  unfold branch,raise,inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 1 eq_refl (here _ _)) as HE;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 2 eq_refl (here _ _)) as HF end.
  cbn [nth] in HK,HE,HF.
  eapply transport;[|eapply base_value;[apply under;exact PMR|apply under;exact PMT|apply under;exact PMJ|apply under;exact PHC| |]].
  - split;[exact HK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|apply under;exact PHX];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]].
  - eapply transport;[|apply under;exact PHZ];split;[apply symmetry;exact HF|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition node_branch G B W R T V I Y J k E F X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HB:derives G (Le k W))
  (HP:derives G (before (property W T V I Y J) E))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  branch ArithmeticEnvironmentInsertionProgram.step_clause G V I (Succ V) (ArithmeticEnvironmentInsertionProgram.query k E F) (inserted J (Succ Y) k X Z).
Proof.
  pose proof (push 4 V G _ MR) as PMR;unfold raise in PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (push 4 V G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 4 V G _ MJ) as PMJ;unfold raise in PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (push 4 V G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 4 V G _ HX) as PHX;unfold raise in PHX;unfold shift in PHX;rewrite ArithmeticCheckerFacts.fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 4 V G _ HZ) as PHZ;unfold raise in PHZ;unfold shift in PHZ;rewrite ArithmeticCheckerFacts.fact_rename in PHZ;cbn [map] in PHZ.
  pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  pose proof (push 4 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  unfold branch,raise,inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 1 eq_refl (here _ _)) as HE;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 2 eq_refl (here _ _)) as HF end.
  cbn [nth] in HK,HE,HF.
  eapply transport;[|eapply node_value;[apply under;exact PMR|apply under;exact PMT|apply under;exact PMJ|apply under;exact PHC| | | | |]].
  - split;[exact HK|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
  - eapply left_equality;[apply symmetry;exact HK|apply under;exact PB].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HE|apply first_bound]].
  - match goal with |-derives ?C _=>exact (premise C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V)
      (ArithmeticEnvironmentInsertionProgram.query k E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply transport;[|apply under;exact PHX];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]].
  - eapply transport;[|apply under;exact PHZ];split;[apply symmetry;exact HF|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticInsertionShiftCases.
Print Assumptions ArithmeticInsertionShiftCases.node_branch.
