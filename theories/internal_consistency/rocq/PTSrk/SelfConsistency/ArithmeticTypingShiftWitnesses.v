(** Hidden sort classifiers and readback endpoints receive actual Shift
    witnesses from established scope, without a target typing assumption. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant
  ArithmeticAuxiliaryTypingConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackShiftCarrier ArithmeticReadbackScopeSyntax ArithmeticShiftOutputSyntax.
Module ArithmeticTypingShiftWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads.ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations.ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport.ArithmeticTypingShiftTransport
  ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition source_field G P op xs j (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
  derives G (Le (nth j xs Zero) (repl_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ (slot op) xs j HF)|exact (source_replacement_bound G P HM)]. Defined.
Definition classifier G P n D t a v k (HM:derives G (conditions P)) (HK:derives G (Le k n))
  (HT:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;unary TSort a]))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
  derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TSort a;unary TSort a]).
Proof.
  eapply classifier_shift;[exact HM| |exact (source_field G P Typing _ 3 HM HT)|exact HN].
  eapply transitive;[exact HK|exact (source_field G P Typing _ 0 HM HT)].
Defined.
Definition readback_witness G q out P n k t d v (HM:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (ArithmeticReadbackScopeSyntax.operation q)) [n;t;d;v])) :
  derives G (ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k (ArithmeticReadbackScopeSyntax.endpoint out t v)).
Proof. exact (ArithmeticReadbackShiftCarrier.new_shift G q out (readback_parameters P) n k t d v (readback_conditions G P HM) HK HF). Defined.
Definition use_child G P Q n D t A k E u B (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (src_bound P)) (slot Typing) [n;D;t;A]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])).
Proof. exact (use_typing G P n D t A k E u B (typing_induction G P Q n D t A HR HF) (shift_context_capacity G P HM) HI HS HT). Defined.
End ArithmeticTypingShiftWitnesses.
Print Assumptions ArithmeticTypingShiftWitnesses.classifier.
Print Assumptions ArithmeticTypingShiftWitnesses.readback_witness.
Print Assumptions ArithmeticTypingShiftWitnesses.use_child.
