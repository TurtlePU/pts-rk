(** Literal binary source clauses supply strictly smaller annotated children
    for the bounded interchange induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors
  ArithmeticInterchangeCarrier ArithmeticInterchangeSyntax ArithmeticInterchangeNodes.
Module ArithmeticInterchangeNodeSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors
  ArithmeticInterchangeSyntax.ArithmeticInterchangeSyntax.
Definition node_step G q B S W T j k u v t s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W))
  (HP:derives G (before (property B S (Succ B) T (Succ W)) t)) (HK:derives G (Le j k))
  (HS:derives G (fact S (Succ B) Substitute [j;u;t;s]))
  (HX:derives G (fact S (Succ B) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact S (Succ B) Shift [Succ k;t;h]))
  (HY:derives G (fact S (Succ B) Substitute [j;v;h;y])) :
  branch (clause q) G B S (Succ B) (invoke Substitute [j;u;t;s]) (Eq x y).
Proof.
  set (l:=size q).
  pose proof (push l B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push l B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push l B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push l B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
  pose proof (push l B G _ HK) as PHK.
  pose proof (push l B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS.
  pose proof (push l B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map] in PHX.
  pose proof (push l B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV.
  pose proof (push l B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  pose proof (push l B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map] in PHY.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>pose proof (argument C (clause q) S (Succ B) Substitute
    [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
    [j;u;t;s] 2 (head_exact q) (here _ _)) as HI end.
  rewrite local_size in HI;fold l in HI;cbn [nth] in HI.
  eapply ArithmeticInterchangeNodes.node_square;
    [apply under;exact PMS|apply under;exact PMT|apply under;exact PHC|apply under;exact PHK|
      apply under;exact PHV| | | |apply under;exact PHX| |apply under;exact PHY].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]].
  - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply second_bound]].
  - eapply transport;[|apply under;exact PHS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticInterchangeNodeSteps.
Print Assumptions ArithmeticInterchangeNodeSteps.node_step.
