(** A scoped extension has an actual lookup at every index below its length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticDiscreteOrder ArithmeticOrderDifference ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
  ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupTotalSyntax.
Module ArithmeticEnvironmentLookupTotalNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction
  ArithmeticEnvironmentLookupTotalSyntax.ArithmeticEnvironmentLookupTotalSyntax.
Definition successor_node G W R d Y U E a i
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BE:derives G (Le (binary GExtend E a) W))
  (BI:derives G (Le (Succ i) W))
  (HP:derives G (certificate W Y U E i)) :
  derives G (certificate W Y U (binary GExtend E a) (Succ i)).
Proof.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S BE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
  pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula rename_term] in PI.
  eapply ex_elim;[exact HP|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
  eapply introduce;[eapply and_left;apply here|].
  eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact PT|eapply and_right;apply here|].
  eapply head_bound;[apply under;exact PE|apply under;exact PI|eapply and_left;apply here|apply under;exact PC].
Defined.
Definition positive_node G W R d T Y U n k E a i
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BE:derives G (Le (binary GExtend E a) W))
  (BI:derives G (Le i W))
  (HK:derives G (Le i k))
  (HN:derives G (Le (Succ Zero) i))
  (HP:derives G (at_code W T Y U E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E])) :
  derives G (certificate W Y U (binary GExtend E a) i).
Proof.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S BE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
  pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula] in PI.
  pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK.
  pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite at_rename in PP.
  pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map] in PS.
  eapply ex_elim;[exact (ArithmeticOrderDifference.total G (Succ Zero) i HN)|].
  unfold shift_formula;rewrite certificate_rename,binary_rename.
  match goal with |-derives ?C _=>assert (EI:derives C (Eq (shift_term i) (Succ (Var 0)))) end.
  { eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|].
    eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. }
  eapply index_equal;[apply symmetry;exact EI|].
  eapply successor_node;[apply under;exact PT|apply under;exact PC|apply under;exact PE| |].
  - eapply left_equality;[exact EI|apply under;exact PI].
  - eapply use_at;[apply under;exact PP|apply under;exact PS|].
    eapply left_equality;[exact EI|apply under;exact PK].
Defined.
Definition extension_node G W R d T Y U n k E a i
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BE:derives G (Le (binary GExtend E a) W))
  (BA:derives G (Le a W))
  (BI:derives G (Le i W))
  (HK:derives G (Le (Succ i) (Succ k)))
  (HP:derives G (at_code W T Y U E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E])) :
  derives G (certificate W Y U (binary GExtend E a) i).
Proof.
  eapply or_elim;[exact (discrete G Zero i (zero G i))| |].
  - eapply index_equal;[apply here|].
    eapply introduce;[apply under;exact BA|].
    eapply ArithmeticHereditaryConstructors.get_zero;[apply under;exact MT|].
    eapply head_bound;[apply under;exact BE|apply zero|apply under;exact BA|apply under;exact CY].
  - eapply positive_node;[apply under;exact MT|apply under;exact CY|apply under;exact BE|apply under;exact BI|
      apply reflects;apply under;exact HK|apply here|apply under;exact HP|apply under;exact HS].
Defined.
End ArithmeticEnvironmentLookupTotalNodes.
Print Assumptions ArithmeticEnvironmentLookupTotalNodes.extension_node.
