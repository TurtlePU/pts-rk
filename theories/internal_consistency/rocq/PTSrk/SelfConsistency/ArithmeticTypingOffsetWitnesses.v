(** Hidden classifiers and readback endpoints receive actual fixed-model offset witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticOffsetShiftOutputSyntax ArithmeticReadbackScopeSyntax.
Module ArithmeticTypingOffsetWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetHeads.ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations
 ArithmeticTypingOffsetTransport.ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax
 ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.
Definition source_field G P op xs j (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
  derives G (Le (nth j xs Zero) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ (slot op) xs j HF)|exact (source_input_bound G P HM)]. Defined.
Definition classifier G P n D t a v k (HM:derives G (conditions P)) (HK:derives G (Le k n))
  (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;unary TSort a]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
  derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;unary TSort a;unary TSort a]).
Proof.
  eapply classifier_offset;[exact HM| |exact (source_field G P Typing _ 3 HM HT)|exact HN].
  eapply transitive;[exact HK|exact (source_field G P Typing _ 0 HM HT)].
Defined.
Definition readback_witness G out P n k t d v (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [n;t;d;v])) :
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) n k
 (ArithmeticReadbackScopeSyntax.endpoint out t v)).
Proof. exact (scoped_offset G P n k _ HM HK (readback_scope G out P n t d v HM HF)). Defined.
Definition use_child G P Q n D t A k E u B (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;t;A]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Add n (amount P);E;u;B])).
Proof. exact (use_typing G P n D t A k E u B (typing_induction G P Q n D t A HR HF) (offset_context_capacity G P HM) HI HS HT). Defined.
End ArithmeticTypingOffsetWitnesses.
Print Assumptions ArithmeticTypingOffsetWitnesses.classifier.
Print Assumptions ArithmeticTypingOffsetWitnesses.readback_witness.
Print Assumptions ArithmeticTypingOffsetWitnesses.use_child.
