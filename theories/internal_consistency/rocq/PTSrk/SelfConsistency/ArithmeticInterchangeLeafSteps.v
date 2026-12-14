(** Literal original leaf branches discharge the interchange conclusion
    using the separately proved numerical cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs ArithmeticGroundHornSyntax
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticSubstitutionVariableCases ArithmeticInterchangeCarrier
  ArithmeticInterchangeSort ArithmeticInterchangeLowVariables ArithmeticInterchangeHighVariables.
Module ArithmeticInterchangeLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.

Definition sort_step G B S W T j k u v t s x h y (MT:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Substitute [j;u;t;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;t;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : branch subst_sort G B S (Succ B) (invoke Substitute [j;u;t;s]) (Eq x y).
Proof.
  pose proof (push 4 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 4 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 4 B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push 4 B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  pose proof (push 4 B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map rename_term] in PHY.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>pose proof (argument C subst_sort S (Succ B) Substitute
    [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [j;u;t;s] 2 eq_refl (here _ _)) as HI end.
  eapply ArithmeticInterchangeSort.sort_square;[apply under;exact PMT| |apply under;exact PHX| |apply under;exact PHY].
  - eapply transport;[|apply under;exact PHS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition variable_step G q B S W T j k u v t s x h y
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v])) (HS:derives G (fact T (Succ W) Substitute [j;u;t;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;t;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) :
  branch (clause q) G B S (Succ B) (invoke Substitute [j;u;t;s]) (Eq x y).
Proof.
  set (l:=size q).
  pose proof (push l B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push l B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push l B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite ArithmeticInterchangeCarrier.limit_rename in PHC.
  pose proof (push l B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push l B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push l B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push l B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push l B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  pose proof (push l B G _ HY) as PHY;unfold raise in PHY;rewrite fact_rename in PHY;cbn [map rename_term] in PHY.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) S (Succ B) Substitute
      [Var 0;Var 1;unary TVar (Var 2);output q] [j;u;t;s] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) S (Succ B) Substitute
      [Var 0;Var 1;unary TVar (Var 2);output q] [j;u;t;s] 2 (head_exact q) (here _ _)) as HI;
    pose proof (input_fact C q S (Succ B) (invoke Substitute [j;u;t;s]) (here _ _)) as HnumS
  end.
  rewrite local_size in Hcut,HI,HnumS;fold l in Hcut,HI,HnumS;cbn [nth] in Hcut,HI.
  match goal with |-derives ?C _=>
    assert (Hnum:derives C (fact (up l T) (Succ (up l W)) Natural [Var 2;number q])) by
      (exact (ArithmeticInterchangeCarrier.lift_fact C (up l B) (up l W) (up l S) (up l T) Natural
        [Var 2;number q] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HnumS));
    assert (Hsub:derives C (fact (up l T) (Succ (up l W)) Substitute [up l j;up l u;unary TVar (Var 2);up l s]));
    [|assert (Hshift:derives C (fact (up l T) (Succ (up l W)) Shift [Succ (up l k);unary TVar (Var 2);up l h]))]
  end.
  - eapply transport;[|apply under;exact PHS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - destruct q;cbn [number] in Hnum.
    + eapply ArithmeticInterchangeLowVariables.below;
        [apply under;exact PMT|apply under;exact PHK|exact Hnum| |exact Hsub|apply under;exact PHX|exact Hshift|apply under;exact PHY].
      eapply right_equality;[exact Hcut|].
      exact (and_left _ _ _ (tests _ subst_below S (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))).
    + eapply ArithmeticInterchangeLowVariables.selected;
        [apply under;exact PMT|apply under;exact PHK| |exact Hsub|apply under;exact PHX|apply under;exact PHV|exact Hshift|apply under;exact PHY].
      eapply two_equal;[apply eq_reflexivity|exact Hcut|exact Hnum].
    + match goal with |-derives ?C _=>
        pose proof (premise C subst_above S (Succ B) (invoke Substitute [j;u;t;s]) 2 Natural [Var 3;Var 4]
          ltac:(cbn;lia) eq_refl (here _ _)) as HpredS;
        assert (Hpred:derives C (fact (up l T) (Succ (up l W)) Natural [Var 3;Var 4])) by
          (exact (ArithmeticInterchangeCarrier.lift_fact C (up l B) (up l W) (up l S) (up l T) Natural
            [Var 3;Var 4] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HpredS))
      end.
      eapply ArithmeticInterchangeHighVariables.above;
        [apply under;exact PMT|exact Hnum|exact Hpred| |exact Hsub|apply under;exact PHX|exact Hshift|apply under;exact PHY].
      eapply left_equality;[exact Hcut|].
      exact (and_left _ _ _ (tests _ subst_above S (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))).
Defined.
End ArithmeticInterchangeLeafSteps.
Print Assumptions ArithmeticInterchangeLeafSteps.sort_step.
Print Assumptions ArithmeticInterchangeLeafSteps.variable_step.
