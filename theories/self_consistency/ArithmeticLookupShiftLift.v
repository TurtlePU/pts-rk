(** Lookup transport under a lifted context insertion. The selected
    declaration and recursive parent cases use the original guarded views. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues ArithmeticLookupConstructors ArithmeticLookupViews ArithmeticContextSuccessorView
  ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.

From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticContextInsertionCutoff ArithmeticLookupShiftLeaves ArithmeticLookupShiftSuccessor.
Module ArithmeticLookupShiftLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.ArithmeticLookupShiftSyntax.

Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.

Definition from_successor G P n k D E B i j t u
  (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HB:derives G (fact (context_table P) (Succ (context_bound P)) Scope [Succ n;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HK:derives G (Le k n))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P)))
  (HV:derives G (ArithmeticLookupViews.successor_view (src_bound P) (src_table P) D i t)) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  pose proof (push 2 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (src_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP.
  pose proof (push 2 (src_bound P) G _ HI) as PHI;unfold raise in PHI. rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [rename_term] in PHI.
  pose proof (push 2 (src_bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
  pose proof (push 2 (src_bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
  pose proof (push 2 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (push 2 (src_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (src_bound P) G _ HJ) as PHJ;unfold raise in PHJ. rewrite bump_rename in PHJ;cbn [rename_term] in PHJ.
  pose proof (push 2 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  unfold ArithmeticLookupViews.successor_view in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (ArithmeticLookupShiftSuccessor.successor_complete _ (up_parameters 2 P)).
  - apply under;exact PHM.
  - apply under;exact PHP.
  - apply under;exact PHI.
  - apply under;exact PHD.
  - apply under;exact PHE.
  - apply under;exact PHB.
  - apply under;exact PHS.
  - apply under;exact PHJ.
  - apply here.
  - apply under;exact PHW.
  - apply under;exact PHK.
Defined.

Definition lift_complete G P n k D E A B i j t u
  (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HB:derives G (fact (context_table P) (Succ (context_bound P)) Scope [Succ n;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P)))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [binary GExtend D A;i;t])) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  pose proof (ArithmeticContextInsertionCutoff.cutoff G _ _ _ _ _ _ n D k E (insertion_model G P HM) HI) as HK.
  pose proof (ArithmeticLookupViews.lookup_view G _ _ D A i t (source_original G P HM) HL) as HV.
  eapply or_elim;[exact HV| |].
  - eapply (ArithmeticLookupShiftLeaves.lifted_zero _ P);[apply under;exact HM|apply under;exact HE|apply under;exact HA|apply under;exact HS|apply under;exact HJ|apply here|apply under;exact HW].
  - eapply (from_successor _ P);[apply under;exact HM|apply under;exact HP|apply under;exact HI|apply under;exact HD|apply under;exact HE|apply under;exact HB|apply under;exact HS|apply under;exact HJ|apply under;exact HK|apply under;exact HW|apply here].
Defined.
End ArithmeticLookupShiftLift.
Print Assumptions ArithmeticLookupShiftLift.lift_complete.
