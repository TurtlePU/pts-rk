(** Every original readback clause constructs its exact expansion count.
    Recursive uses descend on literal certificate children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackCostSyntax ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput ArithmeticReadbackCostAssembly
 ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackLeafSteps ArithmeticReadbackCostConstructors.
Module ArithmeticReadbackCostSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackCostSyntax.ArithmeticReadbackCostSyntax
  ArithmeticReadbackCostOutput.ArithmeticReadbackCostOutput.
Definition atomic_step G V W R m T U k t d v
 (HM:derives G (ArithmeticReadbackCostProgram.model W R m U)) (HC:derives G (Le (limit V) W))
 (HP:derives G (before (property V W T U) d)) (HB:derives G (Le d V)) :
 branch read_atomic G V R m T (Succ V) (query ReadN [k;t;d;v]) (measured W U true d).
Proof.
  pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackCostProgram.model_rename in PM.
  pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold branch,raise;rewrite measured_rename.
  match goal with |-derives ?C _=>
   pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
    [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 2 eq_refl (here _ _)) as ED;
   pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;d;v])
    0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply code_equal;[exact ED|].
  eapply ArithmeticReadbackCostAssembly.atomic;
   [apply under;exact PM|apply under;exact PC|eapply left_equality;[apply symmetry;exact ED|apply under;exact PB]|].
  eapply (use_one _ false);[eapply prior_one;
   [apply under;exact PP|eapply right_equality;[exact ED|apply right_bound]]|exact HS].
Defined.
Definition expansion_step G V W R m T U k t d v
 (HM:derives G (ArithmeticReadbackCostProgram.model W R m U)) (HC:derives G (Le (limit V) W))
 (HP:derives G (before (property V W T U) d)) (HB:derives G (Le d V)) :
 branch read_expand G V R m T (Succ V) (query ReadN [k;t;d;v]) (measured W U true d).
Proof.
  pose proof (push 6 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackCostProgram.model_rename in PM.
  pose proof (push 6 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 6 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold branch,raise;rewrite measured_rename.
  match goal with |-derives ?C _=>
   pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
    [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 2 eq_refl (here _ _)) as ED;
   pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [k;t;d;v])
    1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply code_equal;[exact ED|].
  eapply ArithmeticReadbackCostAssembly.expansion;
   [apply under;exact PM|apply under;exact PC|eapply left_equality;[apply symmetry;exact ED|apply under;exact PB]|].
  eapply (use_one _ true);[eapply prior_one;
   [apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HS].
Defined.
Definition node_step G q V W R m T U k t d v
 (HM:derives G (ArithmeticReadbackCostProgram.model W R m U)) (HC:derives G (Le (limit V) W))
 (HP:derives G (before (property V W T U) d)) (HB:derives G (Le d V)) :
 branch (ArithmeticReadbackNodeCases.clause q) G V R m T (Succ V)
 (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v])
 (measured W U (ArithmeticReadbackNodeCases.normal q) d).
Proof.
  pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackCostProgram.model_rename in PM.
  pose proof (push 7 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold branch;rewrite ArithmeticReadbackNodeCases.local_size;unfold raise;rewrite measured_rename.
  match goal with |-derives ?C _=>
   pose proof (argument C (ArithmeticReadbackNodeCases.clause q) R m T (Succ V)
    (slot (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q)
    [k;t;d;v] 2 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as ED;
   pose proof (ArithmeticReadbackNodeCases.first_premise C q R m T (Succ V)
    (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v]) (here _ _)) as HA;
   pose proof (ArithmeticReadbackNodeCases.second_premise C q R m T (Succ V)
    (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v]) (here _ _)) as HD
  end.
  cbn [ArithmeticReadbackNodeCases.arguments nth] in ED;rewrite ArithmeticReadbackNodeCases.local_size in ED.
  eapply code_equal;[exact ED|].
  eapply ArithmeticReadbackCostAssembly.node;
   [apply under;exact PM|apply under;exact PC|eapply left_equality;[apply symmetry;exact ED|apply under;exact PB]| |].
  - eapply (use_one _ (ArithmeticReadbackNodeCases.first_normal q));[eapply prior_one;
     [apply under;exact PP|eapply right_equality;[exact ED|apply first_bound]]|exact HA].
  - eapply (use_one _ true);[eapply prior_one;
     [apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HD].
Defined.
Definition leaf_step G variable V W R m T U k t d v
 (HM:derives G (ArithmeticReadbackCostProgram.model W R m U)) (HC:derives G (Le (limit V) W))
 (HB:derives G (Le d V)) :
 branch (ArithmeticReadbackLeafSteps.clause variable) G V R m T (Succ V) (query ReadA [k;t;d;v])
 (measured W U false d).
Proof.
  pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackCostProgram.model_rename in PM.
  pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
  unfold branch;rewrite ArithmeticReadbackLeafSteps.local_size;unfold raise;rewrite measured_rename.
  match goal with |-derives ?C _=>
   pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) R m T (Succ V) (slot ReadA)
    (ArithmeticReadbackLeafSteps.arguments variable) [k;t;d;v] 2 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as ED
  end.
  cbn [ArithmeticReadbackLeafSteps.arguments nth] in ED;rewrite ArithmeticReadbackLeafSteps.local_size in ED.
  eapply code_equal;[exact ED|].
  eapply ArithmeticReadbackCostOutput.introduce;[apply zero|].
  eapply (ArithmeticReadbackCostConstructors.leaf _ variable);[apply under;exact PM|].
  eapply head_bound;[apply under;exact PC|eapply left_equality;[apply symmetry;exact ED|apply under;exact PB]|apply zero].
Defined.
End ArithmeticReadbackCostSteps.
Print Assumptions ArithmeticReadbackCostSteps.atomic_step.
Print Assumptions ArithmeticReadbackCostSteps.expansion_step.
Print Assumptions ArithmeticReadbackCostSteps.node_step.
Print Assumptions ArithmeticReadbackCostSteps.leaf_step.
