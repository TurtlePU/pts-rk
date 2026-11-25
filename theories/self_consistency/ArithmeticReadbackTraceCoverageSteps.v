(** Every original readback clause constructs the SAME literal bounded
    trace. The whole-source envelope supplies bounds on actual weak witnesses;
    each recursive use descends on a strict certificate child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackTraceCoverageSyntax ArithmeticReadbackTraceProgram ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceBounds
 ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackLeafSteps ArithmeticReadbackTraceConstructors.
Module ArithmeticReadbackTraceCoverageSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackTraceCoverageSyntax.ArithmeticReadbackTraceCoverageSyntax
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition atomic_step G V W R m T U e k t d v
 (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
 (HP:derives G (before (property V W T U e) d))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query true e k t d v) W)) :
 branch read_atomic G V R m T (Succ V) (query ReadN [k;t;d;v]) (ArithmeticReadbackTraceProgram.fact W U true e k t d v).
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
  unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C read_atomic R m T (Succ V) (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 0 eq_refl (here _ _)) as EN;
  pose proof (argument C read_atomic R m T (Succ V) (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 1 eq_refl (here _ _)) as ET;
  pose proof (argument C read_atomic R m T (Succ V) (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 2 eq_refl (here _ _)) as ED;
  pose proof (argument C read_atomic R m T (Succ V) (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 3 eq_refl (here _ _)) as EU;
  pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;d;v])
   0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 eapply ArithmeticReadbackTraceCarrier.transport;[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.atomic;[apply under;exact PM| |].
 - eapply (use_one _ false);[eapply prior_one;
    [apply under;exact PP|eapply right_equality;[exact ED|apply right_bound]]|exact HS].
 - eapply ArithmeticReadbackTraceCarrier.equal_head;[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition expansion_step G V W R m T U e k t d v
 (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
 (HP:derives G (before (property V W T U e) d))
 (HE:derives G (envelope e V))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query true e k t d v) W)) :
 branch read_expand G V R m T (Succ V) (query ReadN [k;t;d;v]) (ArithmeticReadbackTraceProgram.fact W U true e k t d v).
Proof.
 pose proof (push 6 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 6 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
  unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 V G _ HE) as PE;unfold raise in PE;rewrite envelope_rename in PE.
 unfold branch,raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C read_expand R m T (Succ V) (slot ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 0 eq_refl (here _ _)) as EN;
  pose proof (argument C read_expand R m T (Succ V) (slot ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 1 eq_refl (here _ _)) as ET;
  pose proof (argument C read_expand R m T (Succ V) (slot ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 2 eq_refl (here _ _)) as ED;
  pose proof (argument C read_expand R m T (Succ V) (slot ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 3 eq_refl (here _ _)) as EU;
  pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [k;t;d;v])
   1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  ;pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [k;t;d;v])
   0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WS
 end.
 eapply ArithmeticReadbackTraceCarrier.transport;[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.expansion;[apply under;exact PM|exact WS| | | |].
 - eapply (use_one _ true);[eapply prior_one;
    [apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HS].
 - eapply ArithmeticReadbackTraceCarrier.smaller;[apply reflects|apply under;exact PE].
   match goal with |-derives ?C _=>exact (field_bound C _ _ (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] 1 WS) end.
 - eapply ArithmeticReadbackTraceCarrier.smaller;[apply reflects|apply under;exact PE].
   match goal with |-derives ?C _=>exact (field_bound C _ _ (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] 2 WS) end.
 - eapply ArithmeticReadbackTraceCarrier.equal_head;[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition node_step G q V W R m T U e k t d v
 (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
 (HP:derives G (before (property V W T U e) d))
 (BG:derives G (ArithmeticReadbackTraceBounds.bounds e k t v))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query (ArithmeticReadbackNodeCases.normal q) e k t d v) W)) :
 branch (ArithmeticReadbackNodeCases.clause q) G V R m T (Succ V)
 (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v])
 (ArithmeticReadbackTraceProgram.fact W U (ArithmeticReadbackNodeCases.normal q) e k t d v).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
  unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ BG) as PG;unfold raise in PG;rewrite ArithmeticReadbackTraceBounds.bounds_rename in PG.
 unfold branch;rewrite ArithmeticReadbackNodeCases.local_size;unfold raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackNodeCases.clause q) R m T (Succ V)
   (slot (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q)
   [k;t;d;v] 0 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackNodeCases.clause q) R m T (Succ V)
   (slot (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q)
   [k;t;d;v] 1 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackNodeCases.clause q) R m T (Succ V)
   (slot (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q)
   [k;t;d;v] 2 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackNodeCases.clause q) R m T (Succ V)
   (slot (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q))) (ArithmeticReadbackNodeCases.arguments q)
   [k;t;d;v] 3 (ArithmeticReadbackNodeCases.head_exact q) (here _ _)) as EU;
  pose proof (ArithmeticReadbackNodeCases.first_premise C q R m T (Succ V)
   (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v]) (here _ _)) as HA;
  pose proof (ArithmeticReadbackNodeCases.second_premise C q R m T (Succ V)
   (query (ArithmeticReadbackFunctionSyntax.op (ArithmeticReadbackNodeCases.normal q)) [k;t;d;v]) (here _ _)) as HD
 end.
 cbn [ArithmeticReadbackNodeCases.arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackNodeCases.local_size in EN,ET,ED,EU.
 eapply ArithmeticReadbackTraceCarrier.transport;[exact EN|exact ET|exact ED|exact EU|].
 eapply ArithmeticReadbackTraceConstructors.node;[apply under;exact PM| | | | |].
 - eapply (use_one _ (ArithmeticReadbackNodeCases.first_normal q));[eapply prior_one;
    [apply under;exact PP|eapply right_equality;[exact ED|apply first_bound]]|exact HA].
 - eapply (use_one _ true);[eapply prior_one;
    [apply under;exact PP|eapply right_equality;[exact ED|apply second_bound]]|exact HD].
 - eapply ArithmeticReadbackTraceBounds.envelope_equal;[apply eq_reflexivity|apply symmetry;exact ET|].
   eapply and_left;eapply and_right;apply under;exact PG.
 - eapply ArithmeticReadbackTraceBounds.envelope_equal;[apply eq_reflexivity|apply symmetry;exact EU|].
   eapply and_right;eapply and_right;apply under;exact PG.
 - eapply ArithmeticReadbackTraceCarrier.equal_head;[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
Definition leaf_step G variable V W R m T U e k t d v
 (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
 (BG:derives G (ArithmeticReadbackTraceBounds.bounds e k t v))
 (HF:derives G (fact T (Succ V) ReadA [k;t;d;v]))
 (HB:derives G (Le (ArithmeticReadbackTraceProgram.query false e k t d v) W)) :
 branch (ArithmeticReadbackLeafSteps.clause variable) G V R m T (Succ V) (query ReadA [k;t;d;v])
 (ArithmeticReadbackTraceProgram.fact W U false e k t d v).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 2 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;
  unfold ArithmeticReadbackTraceProgram.query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 pose proof (push 2 V G _ BG) as PG;unfold raise in PG;rewrite ArithmeticReadbackTraceBounds.bounds_rename in PG.
 pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
 unfold branch;rewrite ArithmeticReadbackLeafSteps.local_size;unfold raise;rewrite ArithmeticReadbackTraceProgram.fact_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) R m T (Succ V) (slot ReadA)
   (ArithmeticReadbackLeafSteps.arguments variable) [k;t;d;v] 0 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as EN;
  pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) R m T (Succ V) (slot ReadA)
   (ArithmeticReadbackLeafSteps.arguments variable) [k;t;d;v] 1 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as ET;
  pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) R m T (Succ V) (slot ReadA)
   (ArithmeticReadbackLeafSteps.arguments variable) [k;t;d;v] 2 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as ED;
  pose proof (argument C (ArithmeticReadbackLeafSteps.clause variable) R m T (Succ V) (slot ReadA)
   (ArithmeticReadbackLeafSteps.arguments variable) [k;t;d;v] 3 (ArithmeticReadbackLeafSteps.head_exact variable) (here _ _)) as EU
 end.
 cbn [ArithmeticReadbackLeafSteps.arguments nth] in EN,ET,ED,EU;rewrite ArithmeticReadbackLeafSteps.local_size in EN,ET,ED,EU.
 eapply ArithmeticReadbackTraceCarrier.transport;[exact EN|exact ET|exact ED|exact EU|].
 eapply (ArithmeticReadbackTraceConstructors.leaf _ variable);[apply under;exact PM| | | |].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PF].
   split;[apply symmetry;exact EN|split;[apply symmetry;exact ET|split;[apply symmetry;exact ED|split;[apply symmetry;exact EU|exact tt]]]].
 - eapply ArithmeticReadbackTraceBounds.envelope_equal;[apply eq_reflexivity|apply symmetry;exact EN|].
   eapply and_left;apply under;exact PG.
 - eapply ArithmeticReadbackTraceBounds.envelope_equal;[apply eq_reflexivity|apply symmetry;exact ET|].
   eapply and_left;eapply and_right;apply under;exact PG.
 - eapply ArithmeticReadbackTraceCarrier.equal_head;[exact EN|exact ET|exact ED|exact EU|apply under;exact PB].
Defined.
End ArithmeticReadbackTraceCoverageSteps.
Print Assumptions ArithmeticReadbackTraceCoverageSteps.atomic_step.
Print Assumptions ArithmeticReadbackTraceCoverageSteps.expansion_step.
Print Assumptions ArithmeticReadbackTraceCoverageSteps.node_step.
Print Assumptions ArithmeticReadbackTraceCoverageSteps.leaf_step.
