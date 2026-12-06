(** Every literal context insertion transports original Lookup after the
    actual type shift and index bump. Complete original-context induction closes
    both insertion clauses; the raw Context guards remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues ArithmeticLookupConstructors ArithmeticLookupViews ArithmeticContextSuccessorView
  ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.

From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticContextInsertionRules ArithmeticContextInsertionViews ArithmeticLookupShiftPoints.
Module ArithmeticLookupShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.ArithmeticLookupShiftSyntax.

Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticContextInsertionViews.ArithmeticContextInsertionViews.

Definition from_insertion G P D n k E i t u j (HM:derives G (conditions P))
  (HP:derives G (before (property P) D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E)) :
  derives G (point P D n k E i t u j).
Proof.
  pose proof (push 3 (insert_bound P) G _ HM) as PM3;unfold raise in PM3;rewrite conditions_rename in PM3.
  pose proof (push 6 (insert_bound P) G _ HM) as PM6;unfold raise in PM6;rewrite conditions_rename in PM6.
  pose proof (push 6 (insert_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  eapply ArithmeticContextInsertionRules.cases;[exact (insertion_model G P HM)|exact HI| |].
  - unfold raise;rewrite point_rename.
    match goal with |-derives ?C _=>
      pose proof (base_argument C (aux_table P) (Succ (aux_bound P)) n D k E 0 (here _ _)) as HN;
      pose proof (base_argument C (aux_table P) (Succ (aux_bound P)) n D k E 1 (here _ _)) as HD;
      pose proof (base_argument C (aux_table P) (Succ (aux_bound P)) n D k E 2 (here _ _)) as HK;
      pose proof (base_argument C (aux_table P) (Succ (aux_bound P)) n D k E 3 (here _ _)) as HE
    end.
    cbn [base_arguments nth] in HN,HD,HK,HE.
    eapply ArithmeticLookupShiftPoints.fields_equal;[exact HD|exact HN|exact HK|exact HE|].
    apply ArithmeticLookupShiftPoints.base_complete;apply under;exact PM3.
  - unfold raise;rewrite point_rename.
    match goal with |-derives ?C _=>
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 0 (here _ _)) as HN;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 1 (here _ _)) as HD;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 2 (here _ _)) as HK;
      pose proof (lift_argument C (shift_table P) (Succ (shift_bound P)) (insert_table P) (Succ (insert_bound P)) n D k E 3 (here _ _)) as HE
    end.
    cbn [lift_arguments nth] in HN,HD,HK,HE.
    eapply ArithmeticLookupShiftPoints.fields_equal;[exact HD|exact HN|exact HK|exact HE|].
    eapply (ArithmeticLookupShiftPoints.lift_complete _ (up_parameters 6 P)).
    + apply under;exact PM6.
    + eapply prior;[apply under;exact PP|eapply right_equality;[exact HD|apply first_bound]].
    + eapply and_left;eapply and_right;apply here.
    + eapply and_right;eapply and_right;apply here.
Defined.
Definition point_step G P D n k E i t u j (HM:derives G (conditions P))
  (HP:derives G (before (property P) D)) : derives G (point P D n k E i t u j).
Proof.
  unfold point at 1;apply imp_intro.
  eapply imp_elim;[eapply (from_insertion _ P D n k E i t u j);[apply under;exact HM|apply under;exact HP|apply here]|apply here].
Defined.
Definition at_step G P D (HM:derives G (conditions P))
  (HP:derives G (before (property P) D)) : derives G (at_code P D).
Proof.
  pose proof (push 7 (bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 7 (bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce.
  eapply (point_step _ (up_parameters 7 P));[exact PM|exact PP].
Defined.
Definition all_transport G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end.
  apply here.
Defined.
Definition lookup_transport G P D n k E i t u j (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HJ:derives G (bump k i j)) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [E;j;u]).
Proof.
  pose proof (all_elim G _ D (all_transport G P HM)) as H;rewrite property_inst in H.
  exact (use_at G P D n k E i t u j HM H HI HD HE HL HS HJ).
Defined.
End ArithmeticLookupShift.
Print Assumptions ArithmeticLookupShift.all_transport.
Print Assumptions ArithmeticLookupShift.lookup_transport.
