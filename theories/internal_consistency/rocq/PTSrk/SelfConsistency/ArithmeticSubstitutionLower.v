(** Constructive ordered insertion/substitution transport in actual EA.
    One original-source induction and three fixed carriers cover every binder;
    no target substitution, Code guard or operation totality is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftNodeSquare ArithmeticSubstitutionConstructors
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionTransportLinks ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionLowerSyntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornCases ArithmeticSubstitutionVariableCases
  ArithmeticSubstitutionTransportInputs ArithmeticSubstitutionLowerLeafSteps ArithmeticSubstitutionLowerNodeSteps.
Module ArithmeticSubstitutionLower.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionLowerSyntax.ArithmeticSubstitutionLowerSyntax.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHornCases.ArithmeticHornCases ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Definition point_step G B R V U Z S W T n j k u v t s x h
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HP:derives G (before (property B R V U Z S W T) t))
  (HJ:derives G (Le k j))
  (HK:derives G (Le j n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HO:derives G (fact R (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x]))
  (HH:derives G (fact S (Succ Z) Shift [k;t;h])) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
  pose proof (ArithmeticSubstitutionTransportCarrier.source_capacity G B V Z CV CZ) as CB.
  pose proof (ArithmeticSubstitutionTransportCarrier.target_capacity G Z W CW) as CT.
  pose proof (transitive G B Z W CB CT) as CBW.
  pose proof (ArithmeticSubstitutionTransportCarrier.replacement_code G V U Z S W T n k u v MU MS MT CZ CW (transitive G k j n HJ HK) HU HV) as HCode.
  assert (HHead:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)).
  { eapply ArithmeticSubstitutionTransportCarrier.target_head;[exact CW| | | |].
    - eapply transitive;[apply successor_monotone;exact HK|].
      eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Scope [Succ n;t] 0 HS)|exact CB].
    - apply reflects;exact (field_bound G S (Succ Z) Shift [k;u;v] 2 HV).
    - apply reflects;exact (field_bound G S (Succ Z) Shift [k;t;h] 2 HH).
    - apply reflects;exact (field_bound G S (Succ Z) Shift [k;s;x] 2 HX). }
  pose proof (ArithmeticSubstitutionTransportInputs.lift_fact G B R V Z W T Substitute [j;u;t;s] MR MT CV CZ CW HO) as HOT.
  pose proof (ArithmeticSubstitutionTransportCarrier.target_fact G Z S W T Shift [k;u;v] MS MT CW HV) as HVT.
  pose proof (ArithmeticSubstitutionTransportCarrier.target_fact G Z S W T Shift [k;s;x] MS MT CW HX) as HXT.
  pose proof (ArithmeticSubstitutionTransportCarrier.target_fact G Z S W T Shift [k;t;h] MS MT CW HH) as HHT.
  eapply checker;[|exact MR|eapply and_left;exact HO|eapply and_right;exact HO].
  change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
    G B R (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [Succ j;v;h;x])).
  split;[exact (ArithmeticSubstitutionLowerLeafSteps.sort_step G B R W T j k u v t s x h MR MT CBW HCode HHead HOT HXT HHT)|].
  split;[exact (ArithmeticSubstitutionLowerLeafSteps.variable_step G Below B R W T j k u v t s x h MR MT CBW HJ HVT HOT HXT HHT HCode HHead)|].
  split;[exact (ArithmeticSubstitutionLowerLeafSteps.variable_step G Selected B R W T j k u v t s x h MR MT CBW HJ HVT HOT HXT HHT HCode HHead)|].
  split;[exact (ArithmeticSubstitutionLowerLeafSteps.variable_step G Above B R W T j k u v t s x h MR MT CBW HJ HVT HOT HXT HHT HCode HHead)|].
  split;[exact (ArithmeticSubstitutionLowerNodeSteps.node_step G PiNode B R V U Z S W T n j k u v t s x h MR MU MS MT CV CZ CW HP HJ HK HS HU HV HO HX HH HHead)|].
  split;[exact (ArithmeticSubstitutionLowerNodeSteps.node_step G LamNode B R V U Z S W T n j k u v t s x h MR MU MS MT CV CZ CW HP HJ HK HS HU HV HO HX HH HHead)|].
  split;[exact (ArithmeticSubstitutionLowerNodeSteps.node_step G AppNode B R V U Z S W T n j k u v t s x h MR MU MS MT CV CZ CW HP HJ HK HS HU HV HO HX HH HHead)|exact tt].
Defined.
Definition at_step G B R V U Z S W T t
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HP:derives G (before (property B R V U Z S W T) t)) : derives G (at_code B R V U Z S W T t).
Proof.
  pose proof (push 8 Z G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR.
  pose proof (push 8 Z G _ MU) as PMU;unfold raise in PMU;rewrite model_rename in PMU.
  pose proof (push 8 Z G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 8 Z G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 8 Z G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (push 8 Z G _ CZ) as PCZ;unfold raise in PCZ;cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (push 8 Z G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (push 8 Z G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;repeat apply imp_intro.
  eapply point_step;[relax PMR|relax PMU|relax PMS|relax PMT|relax PCV|relax PCZ|relax PCW|relax PHP|
    apply under,under,under,under,under,under,under,here|
    apply under,under,under,under,under,under,here|
    apply under,under,under,under,under,here|
    apply under,under,under,under,here|
    apply under,under,here|
    apply under,under,under,here|
    apply under,here|apply here].
Defined.
Definition all_transport G B R V U Z S W T
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W)) : derives G (All (property B R V U Z S W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR.
  pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU.
  pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS.
  pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT.
  pose proof (renaming _ _ Datatypes.S CV) as PCV;cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (renaming _ _ Datatypes.S CZ) as PCZ;cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R V U Z S W T)) end.
  apply here.
Defined.
Definition substitute_transport G B R V U Z S W T n j k u v t s x h
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HJ:derives G (Le k j))
  (HK:derives G (Le j n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HO:derives G (fact R (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x]))
  (HH:derives G (fact S (Succ Z) Shift [k;t;h])) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
  pose proof (all_elim G _ t (all_transport G B R V U Z S W T MR MU MS MT CV CZ CW)) as HP;rewrite property_inst in HP.
  eapply use_at;[exact HP|exact (ArithmeticSubstitutionTransportCarrier.source_capacity G B V Z CV CZ)|
    exact HJ|exact HK|exact HS|exact HU|exact HO|exact HV|exact HX|exact HH].
Defined.
End ArithmeticSubstitutionLower.
Print Assumptions ArithmeticSubstitutionLower.all_transport.
Print Assumptions ArithmeticSubstitutionLower.substitute_transport.
