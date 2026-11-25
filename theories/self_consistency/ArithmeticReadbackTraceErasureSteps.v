(** Each literal trace clause reconstructs the original readback clause.
    External leaves/weak steps are transported from the supplied original model;
    recursion descends on the unchanged literal certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackTraceErasureSyntax ArithmeticReadbackTraceProgram ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceCases ArithmeticReadbackTraceErasureBounds ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors.
Module ArithmeticReadbackTraceErasureSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticReadbackTraceErasureSyntax.ArithmeticReadbackTraceErasureSyntax ArithmeticReadbackTraceErasureBounds.ArithmeticReadbackTraceErasureBounds.
Definition atomic_step G V W N R m T H U e k t d v
 (MU:derives G (model W R m U (Succ W)))
 (HP:derives G (before (property V W H U) d))
 (HB:derives G (Le (query (op true) [k;t;d;v]) W))
 : branch (ArithmeticReadbackTraceProgram.atomic_rule) G V T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v)
 (fact U (Succ W) (op true) [k;t;d;v]).
Proof.
 pose proof (push 5 V G _ MU) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 1 (eq_refl) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 2 (eq_refl) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 3 (eq_refl) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 4 (eq_refl) (here _ _)) as EU;
  pose proof (recursive_premise C (ArithmeticReadbackTraceProgram.atomic_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v) 0
   (ArithmeticReadbackTraceProgram.slot false) [Var 0;Var 1;Var 2;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 eapply (transport _ true);[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackConstructors.atomic;[apply under;exact PM| |].
 - eapply (use_one _ false);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply right_bound]]|exact HS].
 - eapply (equal_head _ true);[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition expansion_step G V W N R m T H U e k t d v
 (MT:derives G (model N R m T (Succ N)))
 (MU:derives G (model W R m U (Succ W)))
 (HN:derives G (Le N W))
 (HP:derives G (before (property V W H U) d))
 (HB:derives G (Le (query (op true) [k;t;d;v]) W))
 : branch (ArithmeticReadbackTraceProgram.expansion_rule) G V T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v)
 (fact U (Succ W) (op true) [k;t;d;v]).
Proof.
 pose proof (push 7 V G _ MU) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 7 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 7 V G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 1 (eq_refl) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 2 (eq_refl) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 3 (eq_refl) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 4 (eq_refl) (here _ _)) as EU;
  pose proof (recursive_premise C (ArithmeticReadbackTraceProgram.expansion_rule) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v) 0
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 6;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  ;pose proof (external_premise C ArithmeticReadbackTraceProgram.expansion_rule T (Succ N) H (Succ V)
   (ArithmeticReadbackTraceProgram.query true e k t d v) 0 (slot WeakTarget) [Var 1;Var 2;Var 3;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 eapply (transport _ true);[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticWeakReadbackConstructors.expand;[apply under;exact PM| | |].
 - eapply export;[apply under;exact PT|apply under;exact PM|apply under;exact PN|exact HW].
 - eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HS].
 - eapply (equal_head _ true);[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition node_step G q V W N R m T H U e k t d v
 (MU:derives G (model W R m U (Succ W)))
 (HP:derives G (before (property V W H U) d))
 (HB:derives G (Le (query (op (normal q)) [k;t;d;v]) W))
 : branch (ArithmeticReadbackTraceConstructors.rule q) G V T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v)
 (fact U (Succ W) (op (normal q)) [k;t;d;v]).
Proof.
 pose proof (push 8 V G _ MU) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 8 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 8 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;rewrite ArithmeticReadbackTraceConstructors.node_size;unfold raise;rewrite fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 1 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 2 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 3 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 4 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as EU;
  pose proof (ArithmeticReadbackTraceCases.first_premise C q T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v) (here _ _)) as HA;
  pose proof (ArithmeticReadbackTraceCases.second_premise C q T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v) (here _ _)) as HD
 end.
 cbn [ArithmeticReadbackTraceCases.arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackTraceConstructors.node_size in EN,ET,ED,EU.
 eapply (transport _ (normal q));[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackConstructors.node;[apply under;exact PM| | |].
 - eapply (use_one _ (first_normal q));[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply first_bound]]|exact HA].
 - eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HD].
 - eapply (equal_head _ (normal q));[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition leaf_step G variable V W N R m T H U e k t d v
 (MT:derives G (model N R m T (Succ N)))
 (MU:derives G (model W R m U (Succ W)))
 (HN:derives G (Le N W))
 : branch (ArithmeticReadbackTraceCases.leaf_clause variable) G V T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query false e k t d v)
 (fact U (Succ W) (op false) [k;t;d;v]).
Proof.
 pose proof (push 3 V G _ MU) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 3 V G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 unfold branch;rewrite ArithmeticReadbackTraceCases.leaf_size;unfold raise;rewrite fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 1 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 2 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 3 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 4 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as EU;
  pose proof (ArithmeticReadbackTraceCases.leaf_external C variable T (Succ N) H (Succ V) (ArithmeticReadbackTraceProgram.query false e k t d v) (here _ _)) as HF
 end.
 cbn [ArithmeticReadbackTraceCases.leaf_arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackTraceCases.leaf_size in EN,ET,ED,EU.
 eapply (transport _ false);[exact EN|exact ET|exact ED|exact EU|].
 eapply export;[apply under;exact PT|apply under;exact PM|apply under;exact PN|exact HF].
Defined.
End ArithmeticReadbackTraceErasureSteps.
Print Assumptions ArithmeticReadbackTraceErasureSteps.atomic_step.
Print Assumptions ArithmeticReadbackTraceErasureSteps.expansion_step.
Print Assumptions ArithmeticReadbackTraceErasureSteps.node_step.
Print Assumptions ArithmeticReadbackTraceErasureSteps.leaf_step.
