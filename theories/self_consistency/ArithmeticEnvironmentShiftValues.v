(** Arbitrary accepted finite-environment shifts expose the shifted parent
    and the actual original Shift of the newest value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNumericFunctionSyntax ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticShiftFunctionality ArithmeticEnvironmentShiftView.
Module ArithmeticEnvironmentShiftValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticNumericFunctionSyntax.ArithmeticNumericFunctionSyntax
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticEnvironmentShiftView.ArithmeticEnvironmentShiftView.
Definition empty_branch G W R d T F :
  branch shift_empty G W R d T (Succ W) (query EnvShift [atom GEmpty;F]) (Eq F (atom GEmpty)).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_empty R d T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [atom GEmpty;F] 1 eq_refl (here _ _)) as HO end.
  cbn [nth local_count] in HO;unfold up in HO;rewrite term_identity in HO.
  apply symmetry;exact HO.
Defined.
Definition extension_rejects_empty G W R d T F :
  branch shift_extension G W R d T (Succ W) (query EnvShift [atom GEmpty;F]) (Eq F (atom GEmpty)).
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_extension R d T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [atom GEmpty;F] 0 eq_refl (here _ _)) as HE end.
  cbn [nth] in HE;unfold up,atom in HE;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.numeral_rename in HE.
  eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|exact HE].
Defined.
Definition empty_value G W R d T F (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) EnvShift [atom GEmpty;F])) : derives G (Eq F (atom GEmpty)).
Proof. eapply cases;[|exact HM|exact HF].
  split;[apply empty_branch|split;[apply extension_rejects_empty|exact tt]]. Defined.
Definition use_unique G W T E X Y (HU:derives G (unique W T (Succ W) (slot EnvShift) E))
  (HX:derives G (fact T (Succ W) EnvShift [E;X]))
  (HY:derives G (fact T (Succ W) EnvShift [E;Y])) : derives G (Eq X Y).
Proof.
  eapply apply_unique;[exact HU| | |exact HX|exact HY].
  - apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvShift) [E;X] 1 HX).
  - apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvShift) [E;Y] 1 HY).
Defined.
Definition node_value G B W R T E a F X u
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HU:derives G (unique W T (Succ W) (slot EnvShift) E))
  (HX:derives G (fact T (Succ W) EnvShift [E;X]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [Zero;a;u]))
  (HF:derives G (fact T (Succ W) EnvShift [binary GExtend E a;F])) : derives G (Eq F (binary GExtend X u)).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HU) as PU;unfold raise in PU;rewrite unique_rename in PU.
  pose proof (push 2 W G _ HX) as PX;unfold raise in PX;rewrite fact_rename in PX;cbn [map] in PX.
  pose proof (push 2 W G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
  pose proof (node_view G W R (Succ B) T E a F HM HF) as HV.
  unfold result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite binary_rename.
  eapply transitivity;[eapply and_left;apply here|].
  apply binary_equal.
  - apply symmetry;eapply use_unique;[apply under;exact PU|apply under;exact PX|].
    eapply and_left;eapply and_right;apply here.
  - apply symmetry;eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact PR|apply under;exact PS|].
    eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentShiftValues.
Print Assumptions ArithmeticEnvironmentShiftValues.empty_value.
Print Assumptions ArithmeticEnvironmentShiftValues.node_value.
