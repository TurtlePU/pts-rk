(** The literal binary clauses supply the strictly smaller original
    source codes for constructive substitution transport. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftNodeSquare ArithmeticSubstitutionConstructors
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionTransportLinks ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionTransportSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticFactTransport ArithmeticHornProofs ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticSubstitutionTransportNodes.
Module ArithmeticSubstitutionTransportNodeSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionTransportSyntax.ArithmeticSubstitutionTransportSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Definition node_step G q B R V U Z S W T n j k u v t s x h
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HP:derives G (before (property B R V U Z S W T) t))
  (HJ:derives G (Le j k))
  (HK:derives G (Le k n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HO:derives G (fact R (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x]))
  (HH:derives G (fact S (Succ Z) Shift [Succ k;t;h]))
  (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  branch (clause q) G B R (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  set (l:=size q).
  pose proof (push l B G _ MR) as PMR;unfold raise in PMR. rewrite model_rename in PMR;cbn [rename_term] in PMR.
  pose proof (push l B G _ MU) as PMU;unfold raise in PMU. rewrite model_rename in PMU;cbn [rename_term] in PMU.
  pose proof (push l B G _ MS) as PMS;unfold raise in PMS. rewrite model_rename in PMS;cbn [rename_term] in PMS.
  pose proof (push l B G _ MT) as PMT;unfold raise in PMT. rewrite model_rename in PMT;cbn [rename_term] in PMT.
  pose proof (push l B G _ CV) as PCV;unfold raise in PCV. cbn [rename_formula] in PCV;rewrite ArithmeticScopeCarrier.scope_limit_rename in PCV.
  pose proof (push l B G _ CZ) as PCZ;unfold raise in PCZ. cbn [rename_formula] in PCZ;rewrite ArithmeticShiftEnvelopes.limit_rename in PCZ.
  pose proof (push l B G _ CW) as PCW;unfold raise in PCW. cbn [rename_formula] in PCW;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename in PCW.
  pose proof (push l B G _ HP) as PHP;unfold raise in PHP. rewrite before_rename,property_rename in PHP.
  pose proof (push l B G _ HJ) as PHJ;unfold raise in PHJ.
  pose proof (push l B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push l B G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push l B G _ HU) as PHU;unfold raise in PHU. rewrite fact_rename in PHU;cbn [map rename_term] in PHU.
  pose proof (push l B G _ HV) as PHV;unfold raise in PHV. rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push l B G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO.
  pose proof (push l B G _ HX) as PHX;unfold raise in PHX. rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push l B G _ HH) as PHH;unfold raise in PHH. rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  pose proof (push l B G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;rewrite invoke_rename in PHW;cbn [map] in PHW.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>pose proof (argument C (clause q) R (Succ B) Substitute
    [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
    [j;u;t;s] 2 (head_exact q) (here _ _)) as HI end.
  rewrite local_size in HI;fold l in HI;cbn [nth] in HI.
  eapply ArithmeticSubstitutionTransportNodes.node_complete;
    [apply under;exact PMR|apply under;exact PMU|apply under;exact PMS|apply under;exact PMT|
      apply under;exact PCV|apply under;exact PCZ|apply under;exact PCW|
      apply under;exact PHJ|apply under;exact PHK| |apply under;exact PHU|apply under;exact PHV|
      | | |apply under;exact PHX| |apply under;exact PHW].
  - eapply two_equal;[apply eq_reflexivity|apply symmetry;exact HI|apply under;exact PHS].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply second_bound]].
  - eapply transport;[|apply under;exact PHO].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticSubstitutionTransportNodeSteps.
Print Assumptions ArithmeticSubstitutionTransportNodeSteps.node_step.
