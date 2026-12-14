(** Construct each shifted binder replacement from its original scope,
    within the fixed insertion carrier. No shift of an expanded output is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftNodeSquare ArithmeticSubstitutionConstructors
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionTransportLinks ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionTransportSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticShiftTotality ArithmeticShiftOutputSyntax ArithmeticSubstitutionTransportNodeValues.
Module ArithmeticSubstitutionTransportNodeLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionTransportSyntax.ArithmeticSubstitutionTransportSyntax.
Import ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition with_views G q B R V U Z S W T n j k u v a b s x h c d ub e f aa bb
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HJ:derives G (Le j k))
  (HK:derives G (Le k n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;binary (tag q) a b]))
  (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HA:derives G (at_code B R V U Z S W T a))
  (HB:derives G (at_code B R V U Z S W T b))
  (SP:derives G (ArithmeticSubstitutionNodeView.point q R (Succ B) j u a b s c d ub))
  (LP:derives G (ArithmeticShiftNodeView.point q S (Succ Z) k c d x e f))
  (IP:derives G (ArithmeticShiftNodeView.point q S (Succ Z) (Succ k) a b h aa bb))
  (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  assert (HN:derives G (Le (Succ n) B)) by (apply reflects;exact (field_bound G R (Succ B) Scope [Succ n;binary (tag q) a b] 0 HS)).
  pose proof (ArithmeticSubstitutionTransportLinks.replacement_scope G q B R V U n u ub MR MU CV HN HU (and_left _ _ _ (and_right _ _ _ SP))) as Hscope.
  pose proof (ArithmeticScopeWeakeningSteps.next_monotone G q k n HK) as Hnext.
  pose proof (ArithmeticShiftTotality.shift_total G V U Z S (next q n) (next q k) ub MU MS CZ Hnext Hscope) as HF.
  pose proof (renaming _ _ Datatypes.S MR) as PMR. rewrite model_rename in PMR;cbn [rename_term] in PMR.
  pose proof (renaming _ _ Datatypes.S MU) as PMU. rewrite model_rename in PMU;cbn [rename_term] in PMU.
  pose proof (renaming _ _ Datatypes.S MS) as PMS. rewrite model_rename in PMS;cbn [rename_term] in PMS.
  pose proof (renaming _ _ Datatypes.S MT) as PMT. rewrite model_rename in PMT;cbn [rename_term] in PMT.
  pose proof (renaming _ _ Datatypes.S CV) as PCV. cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (renaming _ _ Datatypes.S CZ) as PCZ. cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (renaming _ _ Datatypes.S CW) as PCW. cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (renaming _ _ Datatypes.S HJ) as PHJ.
  pose proof (renaming _ _ Datatypes.S HK) as PHK.
  pose proof (renaming _ _ Datatypes.S HS) as PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite binary_rename in PHS.
  pose proof (renaming _ _ Datatypes.S HU) as PHU. rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
  pose proof (renaming _ _ Datatypes.S HV) as PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (renaming _ _ Datatypes.S HA) as PHA. rewrite at_rename in PHA;cbn [rename_term] in PHA.
  pose proof (renaming _ _ Datatypes.S HB) as PHB. rewrite at_rename in PHB;cbn [rename_term] in PHB.
  pose proof (renaming _ _ Datatypes.S SP) as PSP. rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term] in PSP.
  pose proof (renaming _ _ Datatypes.S LP) as PLP. rewrite ArithmeticShiftNodeView.point_rename in PLP;cbn [rename_term] in PLP.
  pose proof (renaming _ _ Datatypes.S IP) as PIP. rewrite ArithmeticShiftNodeView.point_rename in PIP;cbn [rename_term] in PIP.
  pose proof (renaming _ _ Datatypes.S HW) as PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map] in PHW.
  eapply ex_elim;[exact HF|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
  eapply ArithmeticSubstitutionTransportNodeValues.values_complete;
    [apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|apply under;exact PHJ|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply under;exact PLP|apply under;exact PIP|apply under;exact PHW|].
  destruct q;cbn [next];eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticSubstitutionTransportNodeLift.
Print Assumptions ArithmeticSubstitutionTransportNodeLift.with_views.
