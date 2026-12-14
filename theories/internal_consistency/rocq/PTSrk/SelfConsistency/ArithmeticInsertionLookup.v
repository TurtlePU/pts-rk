(** Combine bounded-base insertion scope with the complete Lookup theorem.
    The target Context guard is derived internally for every accepted insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticContextInsertionBounds ArithmeticInsertionScopeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticIndexBump
  ArithmeticLookupShiftSetup ArithmeticLookupShift ArithmeticInsertionScopeSyntax ArithmeticInsertionScope.
Module ArithmeticInsertionLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticInsertionScopeSetup.ArithmeticInsertionScopeSetup.
Import ArithmeticIndexBump.ArithmeticIndexBump.
Definition lookup_parameters P V L W T:=ArithmeticLookupShiftSetup.LookupShiftParameters
  (src_bound P) (src_table P) V L (shift_bound P) (shift_table P)
  (context_bound P) (context_table P) W T (insert_bound P) (insert_table P) (aux_bound P) (base_table P).
Definition lookup_conditions G P V L W T (HM:derives G (conditions P))
  (MV:derives G (model V L (Succ V))) (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) (shift_bound P)))
  (CW:derives G (Le (ArithmeticLookupShiftSetup.target_limit (context_bound P)) W)) :
  derives G (ArithmeticLookupShiftSetup.conditions (lookup_parameters P V L W T)).
Proof.
  unfold ArithmeticLookupShiftSetup.conditions,lookup_parameters;cbn [ArithmeticLookupShiftSetup.src_bound ArithmeticLookupShiftSetup.src_table
    ArithmeticLookupShiftSetup.scope_bound ArithmeticLookupShiftSetup.scope_table ArithmeticLookupShiftSetup.shift_bound ArithmeticLookupShiftSetup.shift_table
    ArithmeticLookupShiftSetup.context_bound ArithmeticLookupShiftSetup.context_table ArithmeticLookupShiftSetup.target_bound ArithmeticLookupShiftSetup.target_table
    ArithmeticLookupShiftSetup.insert_bound ArithmeticLookupShiftSetup.insert_table ArithmeticLookupShiftSetup.aux_bound ArithmeticLookupShiftSetup.aux_table].
  apply and_intro;[exact (source_original G P HM)|].
  apply and_intro;[exact MV|].
  apply and_intro;[exact (shift_original G P HM)|].
  apply and_intro;[exact (context_original G P HM)|].
  apply and_intro;[exact MT|].
  apply and_intro;[exact (insertion_model G P HM)|].
  apply and_intro;[exact CV|].
  apply and_intro;[exact CZ|].
  apply and_intro;[exact (shift_context_capacity G P HM)|].
  apply and_intro;[exact CW|apply eq_reflexivity].
Defined.
Definition lookup_transport G P V L W T n D k E i t u j (HM:derives G (conditions P))
  (MV:derives G (model V L (Succ V))) (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) (shift_bound P)))
  (CW:derives G (Le (ArithmeticLookupShiftSetup.target_limit (context_bound P)) W))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HJ:derives G (bump k i j)) : derives G (fact T (Succ W) Lookup [E;j;u]).
Proof.
  exact (ArithmeticLookupShift.lookup_transport G (lookup_parameters P V L W T) D n k E i t u j
    (lookup_conditions G P V L W T HM MV MT CV CZ CW) HI HD
    (and_right _ _ _ (ArithmeticInsertionScope.scoped G P D n k E HM HI HD)) HL HS HJ).
Defined.
End ArithmeticInsertionLookup.
Print Assumptions ArithmeticInsertionLookup.lookup_transport.
