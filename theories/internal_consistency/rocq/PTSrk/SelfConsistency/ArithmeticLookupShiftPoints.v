(** The lookup induction property is stable under equality of all context
    insertion fields; literal zero and lift constructors establish its cases. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues ArithmeticLookupConstructors ArithmeticLookupViews ArithmeticContextSuccessorView
  ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.

From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticLookupShiftLeaves ArithmeticLookupShiftLift.
Module ArithmeticLookupShiftPoints.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.ArithmeticLookupShiftCarrier ArithmeticLookupShiftSyntax.ArithmeticLookupShiftSyntax.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.


Definition D_equal G P D n k E i t u j D' (HE:derives G (Eq D D'))
  (HP:derives G (point P D n k E i t u j)) : derives G (point P D' n k E i t u j).
Proof.
  pose proof (eq_subst G D D' (point (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term k) (shift_term E) (shift_term i) (shift_term t) (shift_term u) (shift_term j))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition n_equal G P D n k E i t u j n' (HE:derives G (Eq n n'))
  (HP:derives G (point P D n k E i t u j)) : derives G (point P D n' k E i t u j).
Proof.
  pose proof (eq_subst G n n' (point (rename_parameters Datatypes.S P) (shift_term D) (Var 0) (shift_term k) (shift_term E) (shift_term i) (shift_term t) (shift_term u) (shift_term j))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition k_equal G P D n k E i t u j k' (HE:derives G (Eq k k'))
  (HP:derives G (point P D n k E i t u j)) : derives G (point P D n k' E i t u j).
Proof.
  pose proof (eq_subst G k k' (point (rename_parameters Datatypes.S P) (shift_term D) (shift_term n) (Var 0) (shift_term E) (shift_term i) (shift_term t) (shift_term u) (shift_term j))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition E_equal G P D n k E i t u j E' (HE:derives G (Eq E E'))
  (HP:derives G (point P D n k E i t u j)) : derives G (point P D n k E' i t u j).
Proof.
  pose proof (eq_subst G E E' (point (rename_parameters Datatypes.S P) (shift_term D) (shift_term n) (shift_term k) (Var 0) (shift_term i) (shift_term t) (shift_term u) (shift_term j))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition fields_equal G P D D' n n' k k' E E' i t u j
  (HD:derives G (Eq D D')) (HN:derives G (Eq n n')) (HK:derives G (Eq k k')) (HE:derives G (Eq E E'))
  (HP:derives G (point P D n k E i t u j)) : derives G (point P D' n' k' E' i t u j).
Proof.
  eapply E_equal;[exact HE|eapply k_equal;[exact HK|eapply n_equal;[exact HN|eapply D_equal;[exact HD|exact HP]]]].
Defined.

Definition base_complete G P n D A i t u j (HM:derives G (conditions P)) :
  derives G (point P D n Zero (binary GExtend D A) i t u j).
Proof.
  unfold point;do 6 apply imp_intro.
  eapply (ArithmeticLookupShiftLeaves.base _ P n D A i j t u).
  - relax HM.
  - do 3 apply under;apply here.
  - do 2 apply under;apply here.
  - apply under,here.
  - apply here.
  - eapply (lookup_head _ P n D (binary GExtend D A) Zero i j t u).
    + relax HM.
    + do 3 apply under;apply here.
    + do 2 apply under;apply here.
    + apply under,here.
    + apply here.
Defined.
Definition lift_complete G P n k D E A B i t u j
  (HM:derives G (conditions P)) (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (point P (binary GExtend D A) (Succ n) (Succ k) (binary GExtend E B) i t u j).
Proof.
  unfold point;do 6 apply imp_intro.
  eapply (ArithmeticLookupShiftLift.lift_complete _ P n k D E A B i j t u).
  - relax HM.
  - relax HP.
  - relax HI.
  - eapply and_left;eapply ArithmeticContextSuccessorView.children.
    + eapply source_original;relax HM.
    + do 4 apply under;apply here.
  - eapply and_left;eapply ArithmeticContextSuccessorView.children.
    + eapply context_original;relax HM.
    + do 3 apply under;apply here.
  - eapply and_right;eapply ArithmeticContextSuccessorView.children.
    + eapply context_original;relax HM.
    + do 3 apply under;apply here.
  - apply under,here.
  - apply here.
  - eapply (lookup_head _ P (Succ n) (binary GExtend D A) (binary GExtend E B) (Succ k) i j t u).
    + relax HM.
    + do 3 apply under;apply here.
    + do 2 apply under;apply here.
    + apply under,here.
    + apply here.
  - relax HA.
  - do 2 apply under;apply here.
Defined.
End ArithmeticLookupShiftPoints.
Print Assumptions ArithmeticLookupShiftPoints.fields_equal.
Print Assumptions ArithmeticLookupShiftPoints.base_complete.
Print Assumptions ArithmeticLookupShiftPoints.lift_complete.
