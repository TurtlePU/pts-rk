(** Both lookup cases construct literal original success. The successor
    carries the selected source declaration rather than iterating envelopes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticOrderDifference ArithmeticBinaryConstructors ArithmeticLookupConstructors ArithmeticContextSerialization ArithmeticScopeSerialization ArithmeticContextLookupTotalSyntax ArithmeticContextLookupOffset.
Module ArithmeticContextLookupTotalNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticContextLookupTotalSyntax.ArithmeticContextLookupTotalSyntax.
Definition zero_node G P B R n D A
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (BN:derives G (Le (Succ n) B)) (BE:derives G (Le (binary GExtend D A) B))
 (HD:derives G (fact R (Succ B) Context [n;D])) (HA:derives G (fact R (Succ B) Scope [n;A])) :
 derives G (result P B R (binary GExtend D A) Zero).
Proof.
 pose proof (ArithmeticContextSerialization.context_code G B R (completion_bound P) (completion_table P) n D MR
 (completion_model G P HM) (and_left _ _ _ (and_right _ _ _ HC)) HD) as CD.
 assert (BI:derives G (Le (Succ Zero) B)) by (eapply transitive;[apply successor_monotone,zero|exact BN]).
 pose proof (ArithmeticContextLookupOffset.initial G P B R n A HM MR HC HA) as H0.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename in PHM.
 pose proof (renaming _ _ S HC) as PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename in PHC.
 pose proof (renaming _ _ S BE) as PBE;cbn [rename_formula] in PBE;cbn [map rename_term] in PBE;rewrite ?binary_rename in PBE.
 pose proof (renaming _ _ S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename in PHA.
 pose proof (renaming _ _ S CD) as PCD;rewrite fact_rename in PCD;cbn [map rename_term] in PCD;rewrite ?binary_rename in PCD.
 eapply ex_elim;[exact (ArithmeticContextLookupOffset.next G P B R n Zero A A HM MR HC BI HA H0)|].
 unfold shift_formula;rewrite result_rename,binary_rename;cbn [rename_term].
 eapply introduce;[relax PHA|eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticLookupConstructors.zero;[eapply completion_model;relax PHM|relax PCD|eapply and_right;eapply and_right;apply here|].
 eapply head_bound;[relax PHC|relax PBE|apply zero|eapply and_left;apply here].
Defined.
Definition successor_value G P B R D A i m a u
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (BE:derives G (Le (binary GExtend D A) B)) (BI:derives G (Le (Succ (Succ i)) B))
 (CA:derives G (fact (completion_table P) (Succ (completion_bound P)) Code [A]))
 (HS:derives G (fact R (Succ B) Scope [m;a])) (HO:derives G (renamed P Zero (Succ i) a u))
 (HL:derives G (fact (completion_table P) (Succ (completion_bound P)) Lookup [D;i;u])) :
 derives G (result P B R (binary GExtend D A) (Succ i)).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename in PHM.
 pose proof (renaming _ _ S HC) as PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename in PHC.
 pose proof (renaming _ _ S BE) as PBE;cbn [rename_formula] in PBE;cbn [map rename_term] in PBE;rewrite ?binary_rename in PBE.
 pose proof (renaming _ _ S BI) as PBI;cbn [rename_formula] in PBI;cbn [map rename_term] in PBI;rewrite ?binary_rename in PBI.
 pose proof (renaming _ _ S CA) as PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;rewrite ?binary_rename in PCA.
 pose proof (renaming _ _ S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename in PHS.
 pose proof (renaming _ _ S HL) as PHL;rewrite fact_rename in PHL;cbn [map rename_term] in PHL;rewrite ?binary_rename in PHL.
 eapply ex_elim;[exact (ArithmeticContextLookupOffset.next G P B R m (Succ i) a u HM MR HC BI HS HO)|].
 unfold shift_formula;rewrite result_rename,binary_rename;cbn [rename_term].
 eapply introduce;[relax PHS|eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticLookupConstructors.successor;[eapply completion_model;relax PHM|relax PCA|relax PHL|eapply and_right;eapply and_right;apply here|].
 eapply head_bound;[relax PHC|relax PBE|apply forget_successor;relax PBI|eapply and_left;apply here].
Defined.
Definition successor_node G P B R D A i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (BE:derives G (Le (binary GExtend D A) B)) (BI:derives G (Le (Succ (Succ i)) B))
 (CA:derives G (fact (completion_table P) (Succ (completion_bound P)) Code [A]))
 (HP:derives G (result P B R D i)) : derives G (result P B R (binary GExtend D A) (Succ i)).
Proof.
 pose proof (push 3 (Add B (offset_bound P)) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename in PHM.
 pose proof (push 3 (Add B (offset_bound P)) G _ HC) as PHC;unfold raise in PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename in PHC.
 pose proof (push 3 (Add B (offset_bound P)) G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula] in PBE;cbn [map rename_term] in PBE;rewrite ?binary_rename in PBE.
 pose proof (push 3 (Add B (offset_bound P)) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR;rewrite ?binary_rename in PMR.
 pose proof (push 3 (Add B (offset_bound P)) G _ BI) as PBI;unfold raise in PBI;cbn [rename_formula] in PBI;cbn [map rename_term] in PBI;rewrite ?binary_rename in PBI.
 pose proof (push 3 (Add B (offset_bound P)) G _ CA) as PCA;unfold raise in PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;rewrite ?binary_rename in PCA.
 unfold result in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename,binary_rename;cbn [rename_term];unfold up in *.
 eapply successor_value;[relax PHM|relax PMR|relax PHC|relax PBE|relax PBI|relax PCA|
 eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition positive_node G P B R n D A i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (BE:derives G (Le (binary GExtend D A) B)) (BI:derives G (Le (Succ i) B))
 (HI:derives G (Le i n)) (HN:derives G (Le (Succ Zero) i))
 (CA:derives G (fact (completion_table P) (Succ (completion_bound P)) Code [A]))
 (HD:derives G (fact R (Succ B) Context [n;D])) (HP:derives G (at_code P B R D)) :
 derives G (result P B R (binary GExtend D A) i).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename in PHM.
 pose proof (renaming _ _ S HC) as PHC;rewrite covers_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename in PHC.
 pose proof (renaming _ _ S BE) as PBE;cbn [rename_formula] in PBE;cbn [map rename_term] in PBE;rewrite ?binary_rename in PBE.
 pose proof (renaming _ _ S MR) as PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR;rewrite ?binary_rename in PMR.
 pose proof (renaming _ _ S BI) as PBI;cbn [rename_formula] in PBI;cbn [map rename_term] in PBI;rewrite ?binary_rename in PBI.
 pose proof (renaming _ _ S HI) as PHI;cbn [rename_formula] in PHI;cbn [map rename_term] in PHI;rewrite ?binary_rename in PHI.
 pose proof (renaming _ _ S CA) as PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;rewrite ?binary_rename in PCA.
 pose proof (renaming _ _ S HD) as PHD;rewrite fact_rename in PHD;cbn [map rename_term] in PHD;rewrite ?binary_rename in PHD.
 pose proof (renaming _ _ S HP) as PHP;rewrite at_rename in PHP;cbn [map rename_term] in PHP;rewrite ?binary_rename in PHP.
 eapply ex_elim;[exact (ArithmeticOrderDifference.total G (Succ Zero) i HN)|].
 unfold shift_formula;rewrite result_rename,binary_rename.
 match goal with |-derives ?C _=>assert (EI:derives C (Eq (shift_term i) (Succ (Var 0)))) end.
 { eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. }
 eapply index_equal;[apply symmetry;exact EI|].
 eapply successor_node;[relax PHM|relax PMR|relax PHC|relax PBE| |relax PCA|].
 - eapply left_equality;[apply successor;exact EI|relax PBI].
 - eapply use_at;[relax PHP|relax PHD|eapply left_equality;[exact EI|relax PHI]].
Defined.
Definition extension_node G P B R n D A i
 (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B))) (HC:derives G (covers P B))
 (BN:derives G (Le (Succ n) B)) (BE:derives G (Le (binary GExtend D A) B))
 (HI:derives G (Le (Succ i) (Succ n)))
 (HD:derives G (fact R (Succ B) Context [n;D])) (HA:derives G (fact R (Succ B) Scope [n;A]))
 (HP:derives G (at_code P B R D)) : derives G (result P B R (binary GExtend D A) i).
Proof.
 pose proof (ArithmeticScopeSerialization.scope_code G B R (completion_bound P) (completion_table P) n A MR
 (completion_model G P HM) (and_left _ _ _ (and_right _ _ _ HC)) HA) as CA.
 eapply or_elim;[exact (discrete G Zero i (zero G i))| |].
 - eapply index_equal;[apply here|eapply zero_node;[relax HM|relax MR|relax HC|relax BN|relax BE|relax HD|relax HA]].
 - eapply positive_node;[relax HM|relax MR|relax HC|relax BE|eapply transitive;[relax HI|relax BN]|
   apply reflects;relax HI|apply here|relax CA|relax HD|relax HP].
Defined.
End ArithmeticContextLookupTotalNodes.
Print Assumptions ArithmeticContextLookupTotalNodes.extension_node.
