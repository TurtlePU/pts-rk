(** Concrete projections of the accepted insertion, lookup and readback
    deductions for the joint Wf/Typing induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticInsertionScope ArithmeticInsertionScopeSetup ArithmeticInsertionConstructors
  ArithmeticInsertionLookup ArithmeticContextInsertionCutoff ArithmeticReadbackShift ArithmeticReadbackScopeSyntax
  ArithmeticIndexBump ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.
Module ArithmeticTypingShiftTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier.
Definition cutoff G P n D k E (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
  derives G (Le k n).
Proof. exact (ArithmeticContextInsertionCutoff.cutoff G _ _ _ _ _ _ n D k E (insertion_model G P HM) HI). Defined.
Definition context_scope G P n D k E (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D])) :
  derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]).
Proof. exact (and_right _ _ _ (ArithmeticInsertionScope.scoped G (insertion_parameters P) D n k E (insertion_conditions G P HM) HI HD)). Defined.
Definition lift_insertion G P n D k E A B (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [Succ n;binary GExtend D A]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P))
    (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)).
Proof. exact (and_left _ _ _ (ArithmeticInsertionConstructors.lift G (insertion_parameters P) n D k E A B (insertion_conditions G P HM) HI HD HS)). Defined.
Definition lookup_transport G P n D k E i t u j (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D]))
  (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HJ:derives G (ArithmeticIndexBump.bump k i j)) :
  derives G (fact (out_original P) (Succ (out_bound P)) Lookup [E;j;u]).
Proof.
  exact (ArithmeticInsertionLookup.lookup_transport G (insertion_parameters P) (lookup_bound P) (lookup_table P)
    (out_bound P) (out_original P) n D k E i t u j (insertion_conditions G P HM)
    (lookup_original G P HM) (target_original G P HM) (lookup_capacity G P HM) (shift_capacity G P HM)
    (lookup_target_capacity G P HM) HI HD (old_replacement_fact G P Lookup _ HM HL) HS HJ).
Defined.
Definition readback_transport G q P n k t d v a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (ArithmeticReadbackScopeSyntax.operation q)) [n;t;d;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackScopeSyntax.operation q)) [Succ n;a;d;b]).
Proof. exact (ArithmeticReadbackShift.readback_transport G q (readback_parameters P) n k t d v a b (readback_conditions G P HM) HK HF HA HB). Defined.
End ArithmeticTypingShiftTransport.
Print Assumptions ArithmeticTypingShiftTransport.lift_insertion.
Print Assumptions ArithmeticTypingShiftTransport.lookup_transport.
Print Assumptions ArithmeticTypingShiftTransport.readback_transport.
