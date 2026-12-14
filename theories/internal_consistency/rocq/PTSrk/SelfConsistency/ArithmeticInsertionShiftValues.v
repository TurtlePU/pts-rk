(** Construct insertion in shifted environments from their literal views. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionConstructors ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftFunctionality ArithmeticShiftFunctionality.
Module ArithmeticInsertionShiftValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax.ArithmeticInsertionShiftSyntax.
Definition construct_base G W Y J X Z v
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BX:derives G (Le X W)) (BZ:derives G (Le Z W))
  (HE:derives G (Eq Z (binary GExtend X v))) : derives G (inserted J (Succ Y) Zero X Z).
Proof.
  eapply transport;[|eapply ArithmeticEnvironmentInsertionConstructors.base;[exact MJ|]].
  - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]].
  - eapply head_bound;[apply zero|exact BX|eapply left_equality;[exact HE|exact BZ]|exact HC].
Defined.
Definition construct_step G W Y J k P Q v X Z
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BK:derives G (Le (Succ k) W))
  (BX:derives G (Le X W)) (BZ:derives G (Le Z W))
  (EX:derives G (Eq X (binary GExtend P v))) (EZ:derives G (Eq Z (binary GExtend Q v)))
  (HP:derives G (inserted J (Succ Y) k P Q)) : derives G (inserted J (Succ Y) (Succ k) X Z).
Proof.
  eapply transport;[|eapply ArithmeticEnvironmentInsertionConstructors.step;[exact MJ|exact HP|]].
  - split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EZ|exact tt]]].
  - eapply head_bound;[exact BK|eapply left_equality;[exact EX|exact BX]|eapply left_equality;[exact EZ|exact BZ]|exact HC].
Defined.
Definition base_value G B W R T Y J E a X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) (binary GExtend E a) Z)) :
  derives G (inserted J (Succ Y) Zero X Z).
Proof.
  pose proof (shift_bound G W T E X HX) as BX.
  pose proof (shift_bound G W T (binary GExtend E a) Z HZ) as BZ.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 W G _ MJ) as PJ;unfold raise in PJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PJ.
  pose proof (push 2 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 W G _ BX) as PX;unfold raise in PX;cbn [rename_formula] in PX.
  pose proof (push 2 W G _ BZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ.
  pose proof (push 2 W G _ HX) as PH;unfold raise,shift in PH;rewrite ArithmeticCheckerFacts.fact_rename in PH;cbn [map] in PH.
  pose proof (ArithmeticEnvironmentShiftView.node_view G W R (Succ B) T E a Z MT HZ) as HV.
  unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise,inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term].
  eapply construct_base;[apply under;exact PJ|apply under;exact PC|apply under;exact PX|apply under;exact PZ|].
  eapply transitivity;[eapply and_left;apply here|].
  apply binary_equal;[|apply eq_reflexivity].
  eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;[apply under;exact PR|apply under;exact PT| |apply under;exact PH].
  eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticInsertionShiftValues.
Print Assumptions ArithmeticInsertionShiftValues.construct_step.
Print Assumptions ArithmeticInsertionShiftValues.base_value.
