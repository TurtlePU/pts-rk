(** Lookup at insertion zero and the selected variable under a lifted
    insertion. The original Code and enclosing Shift guards are constructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues ArithmeticLookupConstructors ArithmeticLookupViews ArithmeticContextSuccessorView
  ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.
Module ArithmeticLookupShiftLeaves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.ArithmeticLookupShiftSyntax.

Definition base G P n D A i j t u (HM:derives G (conditions P))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;binary GExtend D A]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Zero;t;u]))
  (HJ:derives G (bump Zero i j))
  (HW:derives G (Le (invoke Lookup [binary GExtend D A;j;u]) (target_bound P))) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend D A;j;u]).
Proof.
  pose proof (above_value G Zero i j (zero G i) HJ) as HJ0.
  eapply (transport _ _ _ _ [binary GExtend D A;Succ i;u]).
  - split;[apply eq_reflexivity|split;[apply symmetry;exact HJ0|split;[apply eq_reflexivity|exact tt]]].
  - eapply ArithmeticLookupConstructors.successor;[exact (target_original G P HM)| |exact (old_fact G P Lookup _ HM HL)|exact (shifted_fact G P Shift _ HM HS)|].
    + apply (scope_code G P n A HM).
      eapply and_right;exact (ArithmeticContextSuccessorView.children G _ _ n D A (context_original G P HM) HE).
    + eapply left_equality;[apply call_equal|exact HW].
      split;[apply eq_reflexivity|split;[exact HJ0|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition lifted_zero G P n k E A B i j t u (HM:derives G (conditions P))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HD:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HV:derives G (ArithmeticLookupViews.zero_point (src_table P) (Succ (src_bound P)) A i t))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P))) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  assert (HJ0:derives G (Eq j Zero)).
  { eapply below_value;[apply successor_monotone,zero|].
    eapply ArithmeticIndexBump.input_equal;[eapply and_left;exact HV|exact HJ]. }
  eapply (transport _ _ _ _ [binary GExtend E B;Zero;u]).
  - split;[apply eq_reflexivity|split;[apply symmetry;exact HJ0|split;[apply eq_reflexivity|exact tt]]].
  - apply ArithmeticLookupConstructors.zero;[exact (target_original G P HM)|exact (context_code G P (Succ n) E HM HE)| |].
    + eapply (ordered_square _ P);[exact HM|exact HD|exact HS|eapply and_right;exact HV].
    + eapply left_equality;[apply call_equal|exact HW].
      split;[apply eq_reflexivity|split;[exact HJ0|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticLookupShiftLeaves.
Print Assumptions ArithmeticLookupShiftLeaves.base.
Print Assumptions ArithmeticLookupShiftLeaves.lifted_zero.
