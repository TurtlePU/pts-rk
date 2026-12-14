(** Construct both lookup cases from an arbitrary accepted shifted list. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts ArithmeticEnvironmentShiftView ArithmeticEnvironmentLookupShiftSyntax ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticEnvironmentLookupShiftNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftSyntax.ArithmeticEnvironmentLookupShiftSyntax
  ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction.
Definition zero_case G W R d T Y U E a F
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HS:derives G (fact T (Succ W) EnvShift [binary GExtend E a;F])) :
  derives G (certificate W R d Y U F Zero a).
Proof.
  assert (BF:derives G (Le F W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvShift) [binary GExtend E a;F] 1 HS)).
  pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (ArithmeticEnvironmentShiftView.node_view G W R d T E a F HM HS) as HV.
  unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite certificate_rename;cbn [rename_term].
  eapply environment_equal;[apply symmetry;eapply and_left;apply here|].
  eapply zero_value;[apply under;exact PT|apply under;exact PC| | |].
  - eapply left_equality;[eapply and_left;apply here|apply under;exact PF].
  - apply under;exact (variable_bound 2 W G 0 ltac:(lia)).
  - eapply and_right;eapply and_right;apply here.
Defined.
Definition successor_case G W R d T Y U E a F i u
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BI:derives G (Le (Succ i) W))
  (HP:derives G (at_code W R d T Y U E))
  (HS:derives G (fact T (Succ W) EnvShift [binary GExtend E a;F]))
  (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) :
  derives G (certificate W R d Y U F (Succ i) u).
Proof.
  assert (BF:derives G (Le F W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvShift) [binary GExtend E a;F] 1 HS)).
  pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 2 W G _ BI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
  pose proof (push 2 W G _ HG) as PG;unfold raise in PG;rewrite fact_rename in PG;cbn [map] in PG.
  pose proof (ArithmeticEnvironmentShiftView.node_view G W R d T E a F HM HS) as HV.
  unfold ArithmeticEnvironmentShiftView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite certificate_rename;cbn [rename_term].
  eapply environment_equal;[apply symmetry;eapply and_left;apply here|].
  eapply successor_value;[apply under;exact PT|apply under;exact PC| |apply under;exact PI|].
  - eapply left_equality;[eapply and_left;apply here|apply under;exact PF].
  - eapply use_at;[apply under;exact PP| |apply under;exact PG].
    eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticEnvironmentLookupShiftNodes.
Print Assumptions ArithmeticEnvironmentLookupShiftNodes.zero_case.
Print Assumptions ArithmeticEnvironmentLookupShiftNodes.successor_case.
