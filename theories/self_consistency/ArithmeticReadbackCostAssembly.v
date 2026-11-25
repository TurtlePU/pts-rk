(** Assemble actual bounded count witnesses under one fixed polynomial
    carrier. Each conclusion is an existential count, never a totality premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticFormulaActions ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticReadbackNodeCases
 ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput ArithmeticReadbackCostConstructors.
Module ArithmeticReadbackCostAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPairDeductions.ArithmeticPairDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackCostProgram.ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput.ArithmeticReadbackCostOutput.
Definition atomic_value G V W T m H d j
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (unary CVar d) V)) (HJ:derives G (Le j d)) (HF:derives G (fact W H false d j)) :
 derives G (measured W H true (unary CVar d)).
Proof.
 assert (BJ:derives G (Le j (unary CVar d))) by
  (eapply transitive;[exact HJ|apply forget_successor,right_bound]).
 eapply introduce;[exact BJ|].
 eapply ArithmeticReadbackCostConstructors.atomic;[exact HM|exact HF|exact (head_bound G true V W (unary CVar d) j HC HB BJ)].
Defined.
Definition expansion_value G V W T m H w d j
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (binary CConversion w d) V)) (HJ:derives G (Le j d)) (HF:derives G (fact W H true d j)) :
 derives G (measured W H true (binary CConversion w d)).
Proof.
 assert (BJ:derives G (Le (Succ j) (binary CConversion w d))) by
  (eapply transitive;[apply successor_monotone;exact HJ|apply second_bound]).
 eapply introduce;[exact BJ|].
 eapply ArithmeticReadbackCostConstructors.expansion;[exact HM|exact HF|exact (head_bound G true V W (binary CConversion w d) (Succ j) HC HB BJ)].
Defined.
Definition node_values G q V W T m H a b i j
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (binary (certificate_tag q) a b) V))
 (BI:derives G (Le i a)) (BJ:derives G (Le j b))
 (HA:derives G (fact W H (first_normal q) a i)) (HD:derives G (fact W H true b j)) :
 derives G (measured W H (normal q) (binary (certificate_tag q) a b)).
Proof.
 assert (BK:derives G (Le (Add i j) (binary (certificate_tag q) a b))).
 { eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact BI|exact BJ]|].
   eapply transitive;[apply sum_pair|apply forget_successor,right_bound]. }
 eapply introduce;[exact BK|].
 eapply ArithmeticReadbackCostConstructors.node;[exact HM|exact HA|exact HD|exact (head_bound G (normal q) V W (binary (certificate_tag q) a b) (Add i j) HC HB BK)].
Defined.
Definition atomic G V W T m H d
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (unary CVar d) V)) (HD:derives G (measured W H false d)) :
 derives G (measured W H true (unary CVar d)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S HB) as PB;cbn [rename_formula] in PB;rewrite ArithmeticArgumentPruning.unary_rename in PB.
 eapply ex_elim;[exact HD|]. unfold shift_formula;rewrite measured_rename,ArithmeticArgumentPruning.unary_rename.
 eapply atomic_value;[apply under;exact PM|apply under;exact PC|apply under;exact PB|
  eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition expansion G V W T m H w d
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (binary CConversion w d) V)) (HD:derives G (measured W H true d)) :
 derives G (measured W H true (binary CConversion w d)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S HB) as PB;cbn [rename_formula] in PB;rewrite binary_rename in PB.
 eapply ex_elim;[exact HD|]. unfold shift_formula;rewrite measured_rename,binary_rename.
 eapply expansion_value;[apply under;exact PM|apply under;exact PC|apply under;exact PB|
  eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition node_right G q V W T m H a b i
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (binary (certificate_tag q) a b) V))
 (BI:derives G (Le i a)) (HA:derives G (fact W H (first_normal q) a i)) (HD:derives G (measured W H true b)) :
 derives G (measured W H (normal q) (binary (certificate_tag q) a b)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S HB) as PB;cbn [rename_formula] in PB;rewrite binary_rename in PB.
 pose proof (renaming _ _ S BI) as PI;cbn [rename_formula] in PI.
 pose proof (renaming _ _ S HA) as PA;rewrite fact_rename in PA.
 eapply ex_elim;[exact HD|]. unfold shift_formula;rewrite measured_rename,binary_rename.
 eapply node_values;[apply under;exact PM|apply under;exact PC|apply under;exact PB|
  apply under;exact PI|eapply and_left;apply here|apply under;exact PA|eapply and_right;apply here].
Defined.
Definition node G q V W T m H a b
 (HM:derives G (model W T m H)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le (binary (certificate_tag q) a b) V))
 (HA:derives G (measured W H (first_normal q) a)) (HD:derives G (measured W H true b)) :
 derives G (measured W H (normal q) (binary (certificate_tag q) a b)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S HB) as PB;cbn [rename_formula] in PB;rewrite binary_rename in PB.
 pose proof (renaming _ _ S HD) as PD;rewrite measured_rename in PD.
 eapply ex_elim;[exact HA|]. unfold shift_formula;rewrite measured_rename,binary_rename.
 eapply node_right;[apply under;exact PM|apply under;exact PC|apply under;exact PB|
  eapply and_left;apply here|eapply and_right;apply here|apply under;exact PD].
Defined.
End ArithmeticReadbackCostAssembly.
Print Assumptions ArithmeticReadbackCostAssembly.atomic.
Print Assumptions ArithmeticReadbackCostAssembly.expansion.
Print Assumptions ArithmeticReadbackCostAssembly.node.
