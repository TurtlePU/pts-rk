(** Literal insertion-clause elimination for constructive lookup transport. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticClauseArguments ArithmeticHornCases ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction ArithmeticInsertionLookupSyntax ArithmeticInsertionLookupValues ArithmeticEnvironmentInsertionProgram ArithmeticCallBounds.
Module ArithmeticInsertionLookupCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticHornCases.ArithmeticHornCases ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction ArithmeticInsertionLookupSyntax.ArithmeticInsertionLookupSyntax ArithmeticInsertionLookupValues.ArithmeticInsertionLookupValues.
Definition base_branch G W R d T V I Y U k E F i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BF:derives G (Le F W))
  (HG:derives G (get T (Succ W) E i u)) :
  branch ArithmeticEnvironmentInsertionProgram.base_clause G V I (Succ V) (ArithmeticEnvironmentInsertionProgram.query k E F) (result Y U k F i u).
Proof.
  pose proof (push 2 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 V G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 2 V G _ HG) as PG;unfold raise,get in PG;rewrite ArithmeticCheckerFacts.fact_rename in PG;cbn [map rename_term] in PG.
  unfold branch,raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 1 eq_refl (here _ _)) as HE;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.base_clause I (Succ V) Context [Zero;Var 0;binary GExtend (Var 0) (Var 1)] [k;E;F] 2 eq_refl (here _ _)) as HF end.
  cbn [nth] in HK,HE,HF.
  eapply result_equal;[exact HK|exact HF|apply eq_reflexivity|apply eq_reflexivity|].
  eapply base_value;[apply under;exact PT|apply under;exact PU|apply under;exact PC| |].
  - eapply left_equality;[apply symmetry;exact HF|apply under;exact PF].
  - eapply transport;[|apply under;exact PG];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition zero_branch G W R d T V I Y U k E F u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BF:derives G (Le F W))
  (HG:derives G (get T (Succ W) E Zero u)) :
  branch ArithmeticEnvironmentInsertionProgram.step_clause G V I (Succ V) (ArithmeticEnvironmentInsertionProgram.query k E F) (result Y U k F Zero u).
Proof.
  pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 V G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 4 V G _ HG) as PG;unfold raise,get in PG;rewrite ArithmeticCheckerFacts.fact_rename in PG;cbn [map rename_term] in PG.
  unfold branch,raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 1 eq_refl (here _ _)) as HE;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 2 eq_refl (here _ _)) as HF end.
  cbn [nth] in HK,HE,HF.
  eapply result_equal;[exact HK|exact HF|apply eq_reflexivity|apply eq_reflexivity|].
  eapply step_zero_value;[apply under;exact PT|apply under;exact PU|apply under;exact PC| |].
  - eapply left_equality;[apply symmetry;exact HF|apply under;exact PF].
  - eapply transport;[|apply under;exact PG];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition successor_branch G W R d T V I Y U k E F i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BF:derives G (Le F W))
  (BK:derives G (Le k W)) (HP:derives G (at_code W T V I Y U i))
  (HG:derives G (get T (Succ W) E (Succ i) u)) :
  branch ArithmeticEnvironmentInsertionProgram.step_clause G V I (Succ V) (ArithmeticEnvironmentInsertionProgram.query k E F) (result Y U k F (Succ i) u).
Proof.
  pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 V G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 4 V G _ HG) as PG;unfold raise,get in PG;rewrite ArithmeticCheckerFacts.fact_rename in PG;cbn [map rename_term] in PG.
  pose proof (push 4 V G _ BK) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
  unfold branch,raise;rewrite result_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 1 eq_refl (here _ _)) as HE;
    pose proof (argument C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V) Context [Succ (Var 0);binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 3)] [k;E;F] 2 eq_refl (here _ _)) as HF end.
  cbn [nth] in HK,HE,HF.
  eapply result_equal;[exact HK|exact HF|apply eq_reflexivity|apply eq_reflexivity|].
  eapply step_successor_value;[apply under;exact PT|apply under;exact PU|apply under;exact PC| | |apply under;exact PP| |].
  - eapply left_equality;[apply symmetry;exact HF|apply under;exact PF].
  - apply ArithmeticCallBounds.forget_successor;eapply left_equality;[apply symmetry;exact HK|apply under;exact PB].
  - match goal with |-derives ?C _=>exact (premise C ArithmeticEnvironmentInsertionProgram.step_clause I (Succ V)
      (ArithmeticEnvironmentInsertionProgram.query k E F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply transport;[|apply under;exact PG];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticInsertionLookupCases.
Print Assumptions ArithmeticInsertionLookupCases.base_branch.
Print Assumptions ArithmeticInsertionLookupCases.successor_branch.
