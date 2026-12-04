(** Constructive successor lookup transport. Both bounded intermediate
    witnesses are produced before the enclosing original Lookup rule is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues ArithmeticLookupConstructors ArithmeticLookupViews ArithmeticContextSuccessorView
  ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.

From PTSrk.SelfConsistency Require Import ArithmeticIndexBumpTotality ArithmeticShiftOutputSyntax.
Module ArithmeticLookupShiftSuccessor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.ArithmeticLookupShiftSyntax.


Definition with_values G P n k D E B i j t u r a b q
  (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HB:derives G (fact (context_table P) (Succ (context_bound P)) Scope [Succ n;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HV:derives G (ArithmeticLookupViews.successor_point (src_table P) (Succ (src_bound P)) D i t r a))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P)))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;a;b]))
  (HQ:derives G (bump k r q)) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  assert (HJ':derives G (bump (Succ k) (Succ r) j)).
  { eapply ArithmeticIndexBump.input_equal;[eapply and_left;exact HV|exact HJ]. }
  pose proof (ArithmeticIndexBumpValues.successor_square G k r q j HQ HJ') as HJQ.
  eapply (transport _ _ _ _ [binary GExtend E B;Succ q;u]).
  - split;[apply eq_reflexivity|split;[apply symmetry;exact HJQ|split;[apply eq_reflexivity|exact tt]]].
  - eapply ArithmeticLookupConstructors.successor;[exact (target_original G P HM)|exact (scope_code G P (Succ n) B HM HB)| | |].
    + eapply (use_at _ P);[exact HM|exact HP|exact HI|exact HD|exact HE|eapply and_left;eapply and_right;exact HV|exact HA|exact HQ].
    + eapply (ordered_square _ P);[exact HM|exact HA|exact HS|eapply and_right;eapply and_right;exact HV].
    + eapply left_equality;[apply call_equal|exact HW].
      split;[apply eq_reflexivity|split;[exact HJQ|split;[apply eq_reflexivity|exact tt]]].
Defined.

Definition with_shift G P n k D E B i j t u r a b
  (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HB:derives G (fact (context_table P) (Succ (context_bound P)) Scope [Succ n;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HV:derives G (ArithmeticLookupViews.successor_point (src_table P) (Succ (src_bound P)) D i t r a))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P)))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;a;b])) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  pose proof (ArithmeticIndexBumpTotality.total G k r) as HQ.
  pose proof (renaming _ _ Datatypes.S HM) as PHM. rewrite conditions_rename in PHM.
  pose proof (renaming _ _ Datatypes.S HP) as PHP. rewrite at_rename in PHP.
  pose proof (renaming _ _ Datatypes.S HI) as PHI. rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [rename_term] in PHI.
  pose proof (renaming _ _ Datatypes.S HD) as PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
  pose proof (renaming _ _ Datatypes.S HE) as PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
  pose proof (renaming _ _ Datatypes.S HB) as PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (renaming _ _ Datatypes.S HS) as PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (renaming _ _ Datatypes.S HJ) as PHJ. rewrite bump_rename in PHJ;cbn [rename_term] in PHJ.
  pose proof (renaming _ _ Datatypes.S HV) as PHV. rewrite ArithmeticLookupViews.successor_point_rename in PHV;cbn [rename_term] in PHV.
  pose proof (renaming _ _ Datatypes.S HW) as PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  pose proof (renaming _ _ Datatypes.S HA) as PHA. rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
  eapply ex_elim;[exact HQ|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (with_values _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHP|apply under;exact PHI|apply under;exact PHD|apply under;exact PHE|apply under;exact PHB|apply under;exact PHS|apply under;exact PHJ|apply under;exact PHV|apply under;exact PHW|apply under;exact PHA|].
  eapply and_right;apply here.
Defined.

Definition successor_complete G P n k D E B i j t u r a
  (HM:derives G (conditions P))
  (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HB:derives G (fact (context_table P) (Succ (context_bound P)) Scope [Succ n;B]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;u]))
  (HJ:derives G (bump (Succ k) i j))
  (HV:derives G (ArithmeticLookupViews.successor_point (src_table P) (Succ (src_bound P)) D i t r a))
  (HW:derives G (Le (invoke Lookup [binary GExtend E B;j;u]) (target_bound P)))
  (HK:derives G (Le k n)) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [binary GExtend E B;j;u]).
Proof.
  pose proof (new_shift G P n D r a k HM HK HD (and_left _ _ _ (and_right _ _ _ HV))) as HA.
  pose proof (renaming _ _ Datatypes.S HM) as PHM. rewrite conditions_rename in PHM.
  pose proof (renaming _ _ Datatypes.S HP) as PHP. rewrite at_rename in PHP.
  pose proof (renaming _ _ Datatypes.S HI) as PHI. rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [rename_term] in PHI.
  pose proof (renaming _ _ Datatypes.S HD) as PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
  pose proof (renaming _ _ Datatypes.S HE) as PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
  pose proof (renaming _ _ Datatypes.S HB) as PHB. rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
  pose proof (renaming _ _ Datatypes.S HS) as PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (renaming _ _ Datatypes.S HJ) as PHJ. rewrite bump_rename in PHJ;cbn [rename_term] in PHJ.
  pose proof (renaming _ _ Datatypes.S HV) as PHV. rewrite ArithmeticLookupViews.successor_point_rename in PHV;cbn [rename_term] in PHV.
  pose proof (renaming _ _ Datatypes.S HW) as PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
  eapply ex_elim;[exact HA|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
  eapply (with_shift _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHP|apply under;exact PHI|apply under;exact PHD|apply under;exact PHE|apply under;exact PHB|apply under;exact PHS|apply under;exact PHJ|apply under;exact PHV|apply under;exact PHW|].
  eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticLookupShiftSuccessor.
Print Assumptions ArithmeticLookupShiftSuccessor.successor_complete.
