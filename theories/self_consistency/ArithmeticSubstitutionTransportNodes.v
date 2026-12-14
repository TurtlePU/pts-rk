(** Eliminate the original bounded node views, then construct the new
    binder replacement and both recursively transported substitutions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftNodeSquare ArithmeticSubstitutionConstructors
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionTransportLinks ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionTransportSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticSubstitutionTransportNodeLift.
Module ArithmeticSubstitutionTransportNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionTransportSyntax.ArithmeticSubstitutionTransportSyntax.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport.
Definition with_input G q B R V U Z S W T n j k u v a b s x h c d ub e f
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
  (HH:derives G (fact S (Succ Z) Shift [Succ k;binary (tag q) a b;h]))
  (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G q Z S (Succ k) a b h MS HH) as Hview.
  pose proof (push 2 Z G _ MR) as PMR;unfold raise in PMR. rewrite model_rename in PMR;cbn [rename_term] in PMR.
  pose proof (push 2 Z G _ MU) as PMU;unfold raise in PMU. rewrite model_rename in PMU;cbn [rename_term] in PMU.
  pose proof (push 2 Z G _ MS) as PMS;unfold raise in PMS. rewrite model_rename in PMS;cbn [rename_term] in PMS.
  pose proof (push 2 Z G _ MT) as PMT;unfold raise in PMT. rewrite model_rename in PMT;cbn [rename_term] in PMT.
  pose proof (push 2 Z G _ CV) as PCV;unfold raise in PCV. cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (push 2 Z G _ CZ) as PCZ;unfold raise in PCZ. cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (push 2 Z G _ CW) as PCW;unfold raise in PCW. cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (push 2 Z G _ HJ) as PHJ;unfold raise in PHJ.
  pose proof (push 2 Z G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 Z G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite binary_rename in PHS.
  pose proof (push 2 Z G _ HU) as PHU;unfold raise in PHU. rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
  pose proof (push 2 Z G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push 2 Z G _ HA) as PHA;unfold raise in PHA. rewrite at_rename in PHA;cbn [rename_term] in PHA.
  pose proof (push 2 Z G _ HB) as PHB;unfold raise in PHB. rewrite at_rename in PHB;cbn [rename_term] in PHB.
  pose proof (push 2 Z G _ SP) as PSP;unfold raise in PSP. rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term] in PSP.
  pose proof (push 2 Z G _ LP) as PLP;unfold raise in PLP. rewrite ArithmeticShiftNodeView.point_rename in PLP;cbn [rename_term] in PLP.
  pose proof (push 2 Z G _ HH) as PHH;unfold raise in PHH. rewrite fact_rename in PHH;cbn [map rename_term] in PHH;rewrite binary_rename in PHH.
  pose proof (push 2 Z G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map] in PHW.
  unfold ArithmeticShiftNodeView.result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply ArithmeticSubstitutionTransportNodeLift.with_views;[apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|apply under;exact PHJ|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply under;exact PLP|apply here|apply under;exact PHW].
Defined.
Definition with_output G q B R V U Z S W T n j k u v a b s x h c d ub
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
  (HX:derives G (fact S (Succ Z) Shift [k;s;x]))
  (HH:derives G (fact S (Succ Z) Shift [Succ k;binary (tag q) a b;h]))
  (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  assert (HF:derives G (fact S (Succ Z) Shift [k;binary (tag q) c d;x])).
  { eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[eapply and_left;exact SP|split;[apply eq_reflexivity|exact tt]]]. }
  pose proof (ArithmeticShiftNodeView.node_view G q Z S k c d x MS HF) as Hview.
  pose proof (push 2 Z G _ MR) as PMR;unfold raise in PMR. rewrite model_rename in PMR;cbn [rename_term] in PMR.
  pose proof (push 2 Z G _ MU) as PMU;unfold raise in PMU. rewrite model_rename in PMU;cbn [rename_term] in PMU.
  pose proof (push 2 Z G _ MS) as PMS;unfold raise in PMS. rewrite model_rename in PMS;cbn [rename_term] in PMS.
  pose proof (push 2 Z G _ MT) as PMT;unfold raise in PMT. rewrite model_rename in PMT;cbn [rename_term] in PMT.
  pose proof (push 2 Z G _ CV) as PCV;unfold raise in PCV. cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (push 2 Z G _ CZ) as PCZ;unfold raise in PCZ. cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (push 2 Z G _ CW) as PCW;unfold raise in PCW. cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (push 2 Z G _ HJ) as PHJ;unfold raise in PHJ.
  pose proof (push 2 Z G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 Z G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite binary_rename in PHS.
  pose proof (push 2 Z G _ HU) as PHU;unfold raise in PHU. rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
  pose proof (push 2 Z G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push 2 Z G _ HA) as PHA;unfold raise in PHA. rewrite at_rename in PHA;cbn [rename_term] in PHA.
  pose proof (push 2 Z G _ HB) as PHB;unfold raise in PHB. rewrite at_rename in PHB;cbn [rename_term] in PHB.
  pose proof (push 2 Z G _ SP) as PSP;unfold raise in PSP. rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term] in PSP.
  pose proof (push 2 Z G _ HX) as PHX;unfold raise in PHX. rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push 2 Z G _ HH) as PHH;unfold raise in PHH. rewrite fact_rename in PHH;cbn [map rename_term] in PHH;rewrite binary_rename in PHH.
  pose proof (push 2 Z G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map] in PHW.
  unfold ArithmeticShiftNodeView.result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply with_input;[apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|apply under;exact PHJ|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply under;exact PSP|apply here|apply under;exact PHH|apply under;exact PHW].
Defined.
Definition node_complete G q B R V U Z S W T n j k u v a b s x h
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
  (HO:derives G (fact R (Succ B) Substitute [j;u;binary (tag q) a b;s]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x]))
  (HH:derives G (fact S (Succ Z) Shift [Succ k;binary (tag q) a b;h]))
  (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticSubstitutionNodeView.node_view G q B R j u a b s MR HO) as Hview.
  pose proof (push 3 B G _ MR) as PMR;unfold raise in PMR. rewrite model_rename in PMR;cbn [rename_term] in PMR.
  pose proof (push 3 B G _ MU) as PMU;unfold raise in PMU. rewrite model_rename in PMU;cbn [rename_term] in PMU.
  pose proof (push 3 B G _ MS) as PMS;unfold raise in PMS. rewrite model_rename in PMS;cbn [rename_term] in PMS.
  pose proof (push 3 B G _ MT) as PMT;unfold raise in PMT. rewrite model_rename in PMT;cbn [rename_term] in PMT.
  pose proof (push 3 B G _ CV) as PCV;unfold raise in PCV. cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (push 3 B G _ CZ) as PCZ;unfold raise in PCZ. cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (push 3 B G _ CW) as PCW;unfold raise in PCW. cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (push 3 B G _ HJ) as PHJ;unfold raise in PHJ.
  pose proof (push 3 B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 3 B G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite binary_rename in PHS.
  pose proof (push 3 B G _ HU) as PHU;unfold raise in PHU. rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
  pose proof (push 3 B G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push 3 B G _ HA) as PHA;unfold raise in PHA. rewrite at_rename in PHA;cbn [rename_term] in PHA.
  pose proof (push 3 B G _ HB) as PHB;unfold raise in PHB. rewrite at_rename in PHB;cbn [rename_term] in PHB.
  pose proof (push 3 B G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO;rewrite binary_rename in PHO.
  pose proof (push 3 B G _ HX) as PHX;unfold raise in PHX. rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push 3 B G _ HH) as PHH;unfold raise in PHH. rewrite fact_rename in PHH;cbn [map rename_term] in PHH;rewrite binary_rename in PHH.
  pose proof (push 3 B G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map] in PHW.
  unfold ArithmeticSubstitutionNodeView.result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply with_output;[apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|apply under;exact PHJ|apply under;exact PHK|apply under;exact PHS|apply under;exact PHU|apply under;exact PHV|apply under;exact PHA|apply under;exact PHB|apply here|apply under;exact PHX|apply under;exact PHH|apply under;exact PHW].
Defined.
End ArithmeticSubstitutionTransportNodes.
Print Assumptions ArithmeticSubstitutionTransportNodes.node_complete.
