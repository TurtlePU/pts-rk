(** Actual insertion constructors with all new query/local bounds proved.
    The fixed insertion carrier is not enlarged when a binder is crossed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticContextInsertionBounds ArithmeticInsertionScopeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticModelCarrier ArithmeticShiftEnvelopes
  ArithmeticContextInsertionCarrier ArithmeticContextInsertionScoping ArithmeticContextInsertionRules ArithmeticContextInsertionCutoff
  ArithmeticContextSuccessorView ArithmeticInsertionBaseRules ArithmeticInsertionScopeSyntax ArithmeticInsertionScopeSteps ArithmeticInsertionScope.
Module ArithmeticInsertionConstructors.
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
Import ArithmeticCallBounds.ArithmeticCallBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticInsertionScopeSyntax.ArithmeticInsertionScopeSyntax.
Definition source_insertion_bound G P (HM:derives G (conditions P)) :
  derives G (Le (src_bound P) (insert_bound P)).
Proof. eapply transitive;[apply ArithmeticContextInsertionCarrier.source_bound|exact (insertion_capacity G P HM)]. Defined.
Definition source_context_bound G P (HM:derives G (conditions P)) :
  derives G (Le (src_bound P) (context_bound P)).
Proof. eapply transitive;[eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (shift_capacity G P HM)]|exact (shift_context_capacity G P HM)]. Defined.
Definition old_fact G P op xs (HM:derives G (conditions P))
  (HF:derives G (fact (src_table P) (Succ (src_bound P)) op xs)) :
  derives G (fact (context_table P) (Succ (context_bound P)) op xs).
Proof.
  exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_context_bound G P HM)
    (source_original G P HM) (context_original G P HM) HF).
Defined.
Definition new_head G P n D k E (HM:derives G (conditions P))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HK:derives G (Le k n))
  (HE:derives G (envelope (ArithmeticContextInsertionBounds.exponent (src_bound P) D) E)) :
  derives G (Le (ArithmeticContextInsertionBounds.query n D k E) (insert_bound P)).
Proof.
  eapply transitive;[eapply ArithmeticContextInsertionBounds.head_bound|exact (insertion_capacity G P HM)].
  - apply reflects;exact (field_bound G _ _ Context [n;D] 0 HD).
  - apply reflects;exact (field_bound G _ _ Context [n;D] 1 HD).
  - eapply transitive;[exact HK|apply reflects;exact (field_bound G _ _ Context [n;D] 0 HD)].
  - exact HE.
Defined.
Definition base G P n D A (HM:derives G (conditions P))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HA:derives G (fact (src_table P) (Succ (src_bound P)) Scope [n;A]))
  (HW:derives G (fact (aux_table P) (Succ (aux_bound P)) (slot Wf) [Succ n;binary GExtend D A])) :
  derives G (And (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D Zero (binary GExtend D A))
    (result P D n (binary GExtend D A))).
Proof.
  assert (HN:derives G (Le n (src_bound P))) by (apply reflects;exact (field_bound G _ _ Context [n;D] 0 HD)).
  assert (HDD:derives G (Le D (src_bound P))) by (apply reflects;exact (field_bound G _ _ Context [n;D] 1 HD)).
  assert (HAA:derives G (Le A (src_bound P))) by (apply reflects;exact (field_bound G _ _ Scope [n;A] 1 HA)).
  pose proof (ArithmeticContextInsertionScoping.base_scoped G _ _ (src_bound P) n D A (context_original G P HM)
    (context_capacity G P HM) (ArithmeticInsertionScopeSteps.successor_length G _ _ n D HD)
    HDD HAA (old_fact G P Context _ HM HD) (old_fact G P Scope _ HM HA)) as HR.
  apply and_intro;[|exact HR].
  eapply ArithmeticContextInsertionRules.base;[exact (insertion_model G P HM)| | | | |].
  - eapply transitive;[exact HN|exact (source_insertion_bound G P HM)].
  - eapply transitive;[exact HDD|exact (source_insertion_bound G P HM)].
  - eapply transitive;[exact HAA|exact (source_insertion_bound G P HM)].
  - exact (ArithmeticInsertionBaseRules.introduce G _ _ _ _ _ _ n D A (base_certificate G P HM) HN HDD HAA HW (and_right _ _ _ HR)).
  - apply successor_monotone;eapply (new_head _ P);[exact HM|exact HD|apply zero|eapply and_left;exact HR].
Defined.
Definition lift_result G P n D k E A B (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [Succ n;binary GExtend D A]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (result P (binary GExtend D A) (Succ n) (binary GExtend E B)).
Proof.
  pose proof (ArithmeticContextSuccessorView.children G _ _ n D A (source_original G P HM) HD) as HV.
  pose proof (ArithmeticInsertionScope.scoped G P D n k E HM HI (and_left _ _ _ HV)) as HP.
  eapply ArithmeticContextInsertionScoping.lift_scoped.
  - exact (source_original G P HM).
  - exact (shift_original G P HM).
  - exact (context_original G P HM).
  - exact (shift_capacity G P HM).
  - exact (shift_context_capacity G P HM).
  - exact (context_capacity G P HM).
  - exact (ArithmeticInsertionScopeSteps.successor_length G _ _ (Succ n) (binary GExtend D A) HD).
  - apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HD).
  - exact (ArithmeticContextInsertionCutoff.cutoff G _ _ _ _ _ _ n D k E (insertion_model G P HM) HI).
  - eapply and_right;exact HP.
  - eapply and_left;exact HP.
  - eapply and_right;exact HV.
  - exact HS.
Defined.
Definition lift G P n D k E A B (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [Succ n;binary GExtend D A]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (And
    (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B))
    (result P (binary GExtend D A) (Succ n) (binary GExtend E B))).
Proof.
  pose proof (lift_result G P n D k E A B HM HI HD HS) as HR.
  pose proof (ArithmeticContextInsertionCutoff.cutoff G _ _ _ _ _ _ n D k E (insertion_model G P HM) HI) as HK.
  pose proof (new_head G P (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)
    HM HD (successor_monotone _ _ _ HK) (and_left _ _ _ HR)) as HQ.
  apply and_intro;[|exact HR].
  eapply ArithmeticContextInsertionRules.lift;[exact (insertion_model G P HM)| | | | | | |exact HI|exact HS|apply successor_monotone;exact HQ].
  - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 0 HI).
  - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 1 HI).
  - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 2 HI).
  - apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI).
  - eapply transitive;[apply forget_successor,second_bound|].
    eapply transitive;[apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HD)|exact (source_insertion_bound G P HM)].
  - eapply transitive;[apply forget_successor,second_bound|].
    eapply transitive;[exact (call_field G Context [Succ n;binary GExtend D A;Succ k;binary GExtend E B] 3)|exact HQ].
Defined.
End ArithmeticInsertionConstructors.
Print Assumptions ArithmeticInsertionConstructors.base.
Print Assumptions ArithmeticInsertionConstructors.lift.
