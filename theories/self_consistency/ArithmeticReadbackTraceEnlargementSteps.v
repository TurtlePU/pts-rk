(** Literal trace clauses preserve the certificate under envelope enlargement.
    Actual external leaves and weak steps are retained in their original table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackTraceEnlargementSyntax ArithmeticReadbackTraceProgram ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceCases ArithmeticReadbackTraceCarrier ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReadbackTraceBounds ArithmeticClauseInvariant ArithmeticHornProofs ArithmeticTraceSyntax ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors.
Module ArithmeticReadbackTraceEnlargementSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticReadbackTraceEnlargementSyntax.ArithmeticReadbackTraceEnlargementSyntax ArithmeticReadbackTraceCarrier.ArithmeticReadbackTraceCarrier ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticReadbackTraceBounds.ArithmeticReadbackTraceBounds.
Definition atomic_step G V W T m H U D e b k t d v
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (HD:derives G (Le d D))
 (HE:derives G (Le e b))
 (HP:derives G (before (property V W H U D b) d))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query true b k t d v) W))
 : branch (ArithmeticReadbackTraceProgram.atomic_rule) G V T m H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v)
 (ArithmeticReadbackTraceProgram.fact W U true b k t d v).
Proof.
 pose proof (push 5 V G _ MU) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 5 V G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 5 V G _ HE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 0 (eq_refl) (here _ _)) as EE;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 1 (eq_refl) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 2 (eq_refl) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 3 (eq_refl) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;unary CVar (Var 3);Var 4]) [e;k;t;d;v] 4 (eq_refl) (here _ _)) as EU;
  pose proof (recursive_premise C (ArithmeticReadbackTraceProgram.atomic_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v) 0
   (ArithmeticReadbackTraceProgram.slot false) [Var 0;Var 1;Var 2;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 eapply (ArithmeticReadbackTraceCarrier.transport _ true);[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.atomic;[apply under;exact PM| |].
 - eapply (use_one _ false);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply right_bound]]|eapply transitive;[apply forget_successor,right_bound|eapply left_equality;[apply symmetry;exact ED|apply under;exact PD]]|eapply left_equality;[apply symmetry;exact EE|apply under;exact PE]|exact HS].
 - eapply (ArithmeticReadbackTraceCarrier.equal_head _ true);[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition expansion_step G V W T m H U D e b k t d v
 (BG:derives G (bounds b k t v))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (HD:derives G (Le d D))
 (HE:derives G (Le e b))
 (HP:derives G (before (property V W H U D b) d))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query true b k t d v) W))
 : branch (ArithmeticReadbackTraceProgram.expansion_rule) G V T m H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v)
 (ArithmeticReadbackTraceProgram.fact W U true b k t d v).
Proof.
 pose proof (push 7 V G _ BG) as PG;unfold raise in PG;rewrite bounds_rename in PG.
 pose proof (push 7 V G _ MU) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 7 V G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 7 V G _ HE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 0 (eq_refl) (here _ _)) as EE;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 1 (eq_refl) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 2 (eq_refl) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 3 (eq_refl) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot true) ([Var 0;Var 1;Var 2;binary CConversion (Var 3) (Var 4);Var 5]) [e;k;t;d;v] 4 (eq_refl) (here _ _)) as EU;
  pose proof (recursive_premise C (ArithmeticReadbackTraceProgram.expansion_rule) T m H (Succ V) (ArithmeticReadbackTraceProgram.query true e k t d v) 0
   (ArithmeticReadbackTraceProgram.slot true) [Var 0;Var 1;Var 6;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  ;pose proof (external_premise C ArithmeticReadbackTraceProgram.expansion_rule T m H (Succ V)
   (ArithmeticReadbackTraceProgram.query true e k t d v) 0 (slot WeakTarget) [Var 1;Var 2;Var 3;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HW
  ;pose proof (ArithmeticRelativeHornArguments.tests C ArithmeticReadbackTraceProgram.expansion_rule T m H (Succ V)
   (ArithmeticReadbackTraceProgram.query true e k t d v) (here _ _)) as HG
 end.
 eapply (ArithmeticReadbackTraceCarrier.transport _ true);[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.expansion;[apply under;exact PM|exact HW| | | |].
 - eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|eapply transitive;[apply forget_successor,second_bound|eapply left_equality;[apply symmetry;exact ED|apply under;exact PD]]|eapply left_equality;[apply symmetry;exact EE|apply under;exact PE]|exact HS].
 - eapply envelope_equal;[apply eq_reflexivity|apply symmetry;exact ET|].
   eapply and_left;eapply and_right;apply under;exact PG.
 - eapply enlarge;[eapply left_equality;[apply symmetry;exact EE|apply under;exact PE]|].
   cbn [ArithmeticClauseInvariant.tests ArithmeticReadbackTraceProgram.expansion_rule ArithmeticReadbackTraceProgram.root_guards
    ArithmeticReadbackTraceProgram.envelope_guard ArithmeticRelativeHornSyntax.body ArithmeticClauseFormula.conjunction
    ArithmeticHornProofs.constraint_formula ArithmeticTraceSyntax.functional map app] in HG.
   eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HG.
 - eapply (ArithmeticReadbackTraceCarrier.equal_head _ true);[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition node_step G q V W T m H U D e b k t d v
 (BG:derives G (bounds b k t v))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (HD:derives G (Le d D))
 (HE:derives G (Le e b))
 (HP:derives G (before (property V W H U D b) d))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query (normal q) b k t d v) W))
 : branch (ArithmeticReadbackTraceConstructors.rule q) G V T m H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v)
 (ArithmeticReadbackTraceProgram.fact W U (normal q) b k t d v).
Proof.
 pose proof (push 8 V G _ BG) as PG;unfold raise in PG;rewrite bounds_rename in PG.
 pose proof (push 8 V G _ MU) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 8 V G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 8 V G _ HE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 pose proof (push 8 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 8 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;rewrite ArithmeticReadbackTraceConstructors.node_size;unfold raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 0 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as EE;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 1 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 2 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 3 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceConstructors.rule q) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot (normal q)) (ArithmeticReadbackTraceCases.arguments q) [e;k;t;d;v] 4 (ArithmeticReadbackTraceCases.head_exact q) (here _ _)) as EU;
  pose proof (ArithmeticReadbackTraceCases.first_premise C q T m H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v) (here _ _)) as HA;
  pose proof (ArithmeticReadbackTraceCases.second_premise C q T m H (Succ V) (ArithmeticReadbackTraceProgram.query (normal q) e k t d v) (here _ _)) as HQ
 end.
 cbn [ArithmeticReadbackTraceCases.arguments nth] in EE,EN,ET,ED,EU;rewrite ArithmeticReadbackTraceConstructors.node_size in EE,EN,ET,ED,EU.
 eapply (ArithmeticReadbackTraceCarrier.transport _ (normal q));[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.node;[apply under;exact PM| | | | |].
 - eapply (use_one _ (first_normal q));[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply first_bound]]|eapply transitive;[apply forget_successor,first_bound|eapply left_equality;[apply symmetry;exact ED|apply under;exact PD]]|eapply left_equality;[apply symmetry;exact EE|apply under;exact PE]|exact HA].
 - eapply (use_one _ true);[eapply prior_one;[apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|eapply transitive;[apply forget_successor,second_bound|eapply left_equality;[apply symmetry;exact ED|apply under;exact PD]]|eapply left_equality;[apply symmetry;exact EE|apply under;exact PE]|exact HQ].
 - eapply envelope_equal;[apply eq_reflexivity|apply symmetry;exact ET|].
   eapply and_left;eapply and_right;apply under;exact PG.
 - eapply envelope_equal;[apply eq_reflexivity|apply symmetry;exact EU|].
   eapply and_right;eapply and_right;apply under;exact PG.
 - eapply (ArithmeticReadbackTraceCarrier.equal_head _ (normal q));[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition leaf_step G variable V W T m H U e b k t d v
 (BG:derives G (bounds b k t v))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query false b k t d v) W))
 : branch (ArithmeticReadbackTraceCases.leaf_clause variable) G V T m H (Succ V) (ArithmeticReadbackTraceProgram.query false e k t d v)
 (ArithmeticReadbackTraceProgram.fact W U false b k t d v).
Proof.
 pose proof (push 3 V G _ BG) as PG;unfold raise in PG;rewrite bounds_rename in PG.
 pose proof (push 3 V G _ MU) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 3 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;rewrite ArithmeticReadbackTraceCases.leaf_size;unfold raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 1 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 2 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 3 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackTraceCases.leaf_clause variable) T m H (Succ V) (ArithmeticReadbackTraceProgram.slot false) (ArithmeticReadbackTraceCases.leaf_arguments variable) [e;k;t;d;v] 4 (ArithmeticReadbackTraceCases.leaf_head variable) (here _ _)) as EU;
  pose proof (ArithmeticReadbackTraceCases.leaf_external C variable T m H (Succ V) (ArithmeticReadbackTraceProgram.query false e k t d v) (here _ _)) as HF
 end.
 cbn [ArithmeticReadbackTraceCases.leaf_arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackTraceCases.leaf_size in EN,ET,ED,EU.
 eapply (ArithmeticReadbackTraceCarrier.transport _ false);[exact EN|exact ET|exact ED|exact EU|].
 eapply (ArithmeticReadbackTraceConstructors.leaf _ variable);[apply under;exact PM|exact HF| | |].
 - eapply envelope_equal;[apply eq_reflexivity|apply symmetry;exact EN|].
   eapply and_left;apply under;exact PG.
 - eapply envelope_equal;[apply eq_reflexivity|apply symmetry;exact ET|].
   eapply and_left;eapply and_right;apply under;exact PG.
 - eapply (ArithmeticReadbackTraceCarrier.equal_head _ false);[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
End ArithmeticReadbackTraceEnlargementSteps.
Print Assumptions ArithmeticReadbackTraceEnlargementSteps.atomic_step.
Print Assumptions ArithmeticReadbackTraceEnlargementSteps.expansion_step.
Print Assumptions ArithmeticReadbackTraceEnlargementSteps.node_step.
Print Assumptions ArithmeticReadbackTraceEnlargementSteps.leaf_step.
