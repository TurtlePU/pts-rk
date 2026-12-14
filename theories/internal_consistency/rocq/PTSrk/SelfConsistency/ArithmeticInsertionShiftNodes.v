(** The shifted insertion successor, with both shifted heads exposed and
    their common entry identified by original Shift functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftValues ArithmeticCallBounds ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentShiftView ArithmeticShiftFunctionality.
Module ArithmeticInsertionShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax.ArithmeticInsertionShiftSyntax ArithmeticInsertionShiftValues.ArithmeticInsertionShiftValues.
Definition after_left G B W R T V I Y J k E F a P v X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (BK:derives G (Le (Succ k) W)) (BX:derives G (Le X W)) (BZ:derives G (Le Z W))
  (EX:derives G (Eq X (binary GExtend P v))) (HP:derives G (at_code W T V I Y J E))
  (HI:derives G (inserted I (Succ V) k E F)) (HX:derives G (shift T (Succ W) E P))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [Zero;a;v]))
  (HZ:derives G (shift T (Succ W) (binary GExtend F a) Z)) : derives G (inserted J (Succ Y) (Succ k) X Z).
Proof.
  pose proof (push 2 W G _ MR) as PMR;unfold raise in PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (push 2 W G _ MJ) as PMJ;unfold raise in PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 2 W G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
  pose proof (push 2 W G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX.
  pose proof (push 2 W G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula] in PBZ.
  pose proof (push 2 W G _ EX) as PEX;unfold raise in PEX;cbn [rename_formula] in PEX;rewrite binary_rename in PEX.
  pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
  pose proof (push 2 W G _ HI) as PHI;unfold raise in PHI;unfold inserted in PHI;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename in PHI.
  pose proof (push 2 W G _ HX) as PHX;unfold raise in PHX;unfold shift in PHX;rewrite ArithmeticCheckerFacts.fact_rename in PHX;cbn [map] in PHX.
  pose proof (push 2 W G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticCheckerFacts.fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (ArithmeticEnvironmentShiftView.node_view G W R (Succ B) T F a Z MT HZ) as HV.
  unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise,inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term].
  eapply construct_step;[apply under;exact PMJ|apply under;exact PHC|apply under;exact PBK|apply under;exact PBX|apply under;exact PBZ|apply under;exact PEX| |].
  - eapply transitivity;[eapply and_left;apply here|].
    apply binary_equal;[apply eq_reflexivity|].
    eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact PMR| |apply under;exact PHS].
    eapply and_right;eapply and_right;apply here.
  - eapply use_at;[apply under;exact PHP|apply ArithmeticCallBounds.forget_successor;apply under;exact PBK|apply under;exact PHI|apply under;exact PHX|].
    eapply and_left;eapply and_right;apply here.
Defined.
Definition node_value G B W R T V I Y J k E F a X Z
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y))
  (BK:derives G (Le (Succ k) W))
  (HP:derives G (at_code W T V I Y J E)) (HI:derives G (inserted I (Succ V) k E F))
  (HX:derives G (shift T (Succ W) (binary GExtend E a) X))
  (HZ:derives G (shift T (Succ W) (binary GExtend F a) Z)) : derives G (inserted J (Succ Y) (Succ k) X Z).
Proof.
  pose proof (shift_bound G W T (binary GExtend E a) X HX) as BX.
  pose proof (shift_bound G W T (binary GExtend F a) Z HZ) as BZ.
  pose proof (push 2 W G _ MR) as PMR;unfold raise in PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR.
  pose proof (push 2 W G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 2 W G _ MJ) as PMJ;unfold raise in PMJ;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PMJ.
  pose proof (push 2 W G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite limit_rename in PHC.
  pose proof (push 2 W G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula rename_term] in PBK.
  pose proof (push 2 W G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX.
  pose proof (push 2 W G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula] in PBZ.
  pose proof (push 2 W G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP.
  pose proof (push 2 W G _ HI) as PHI;unfold raise in PHI;unfold inserted in PHI;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename in PHI.
  pose proof (push 2 W G _ HZ) as PHZ;unfold raise in PHZ;unfold shift in PHZ;rewrite ArithmeticCheckerFacts.fact_rename in PHZ;cbn [map] in PHZ;rewrite binary_rename in PHZ.
  pose proof (ArithmeticEnvironmentShiftView.node_view G W R (Succ B) T E a X MT HX) as HV.
  unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise,inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term].
  eapply after_left;[apply under;exact PMR|apply under;exact PMT|apply under;exact PMJ|apply under;exact PHC|
    apply under;exact PBK|apply under;exact PBX|apply under;exact PBZ| |apply under;exact PHP|
    apply under;exact PHI| | |apply under;exact PHZ].
  - eapply and_left;apply here.
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticInsertionShiftNodes.
Print Assumptions ArithmeticInsertionShiftNodes.node_value.
