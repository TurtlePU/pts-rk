(** Literal leaf clauses construct substitution after insertion, retaining
    the original Code guard and the proved final head bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornProofs ArithmeticGroundHornSyntax
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticSubstitutionVariableCases ArithmeticModelCarrier ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionTransportAbove.
Module ArithmeticSubstitutionTransportLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.

Definition sort_step G B S W T j k u v t s x h (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le B W)) (HD:derives G (fact T (Succ W) Code [v]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W))
  (HS:derives G (fact T (Succ W) Substitute [j;u;t;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;t;h]))
  : branch subst_sort G B S (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (push 4 B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push 4 B G _ HC) as PHC.
  pose proof (push 4 B G _ HD) as PHD;unfold raise in PHD;rewrite fact_rename in PHD;cbn [map] in PHD.
  pose proof (push 4 B G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite ArithmeticCallSyntax.invoke_rename in PHB;cbn [map] in PHB.
  pose proof (push 4 B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push 4 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 4 B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push 4 B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>pose proof (argument C subst_sort S (Succ B) Substitute
    [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [j;u;t;s] 2 eq_refl (here _ _)) as HI;
    pose proof (premise C subst_sort S (Succ B) (invoke Substitute [j;u;t;s]) 1 Natural [Var 2;Var 3]
      ltac:(cbn;lia) eq_refl (here _ _)) as Hnum end.
  eapply ArithmeticSubstitutionTransportLeaves.sort;[apply under;exact PMT| |apply under;exact PHD| |apply under;exact PHX| |apply under;exact PHB].
  - eapply ArithmeticModelCarrier.original_fact;[apply under;exact PHC|apply under;exact PMS|apply under;exact PMT|exact Hnum].
  - eapply transport;[|apply under;exact PHS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition variable_step G q B S W T j k u v t s x h
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le B W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v])) (HS:derives G (fact T (Succ W) Substitute [j;u;t;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;t;h]))
  (HD:derives G (fact T (Succ W) Code [v])) (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  branch (clause q) G B S (Succ B) (invoke Substitute [j;u;t;s]) (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  set (l:=size q).
  pose proof (push l B G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS.
  pose proof (push l B G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
  pose proof (push l B G _ HC) as PHC.
  pose proof (push l B G _ HK) as PHK;unfold raise in PHK.
  pose proof (push l B G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
  pose proof (push l B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push l B G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX.
  pose proof (push l B G _ HH) as PHH;unfold raise in PHH;rewrite fact_rename in PHH;cbn [map rename_term] in PHH.
  pose proof (push l B G _ HD) as PHD;unfold raise in PHD;rewrite fact_rename in PHD;cbn [map] in PHD.
  pose proof (push l B G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite ArithmeticCallSyntax.invoke_rename in PHB;cbn [map] in PHB.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map].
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
      (exact (ArithmeticModelCarrier.original_fact C (up l B) (up l W) (up l S) (up l T) Natural
        [Var 2;number q] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HnumS));
    assert (Hsub:derives C (fact (up l T) (Succ (up l W)) Substitute [up l j;up l u;unary TVar (Var 2);up l s]));
    [|assert (Hshift:derives C (fact (up l T) (Succ (up l W)) Shift [Succ (up l k);unary TVar (Var 2);up l h]))]
  end.
  - eapply transport;[|apply under;exact PHS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|apply under;exact PHH].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - destruct q;cbn [number] in Hnum.
    + eapply ArithmeticSubstitutionTransportLeaves.below;
        [apply under;exact PMT|apply under;exact PHK|exact Hnum| |apply under;exact PHD|exact Hsub|apply under;exact PHX|exact Hshift|apply under;exact PHB].
      eapply right_equality;[exact Hcut|].
      exact (and_left _ _ _ (tests _ subst_below S (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))).
    + eapply ArithmeticSubstitutionTransportLeaves.selected;
        [apply under;exact PMT|apply under;exact PHK| |apply under;exact PHD|exact Hsub|apply under;exact PHX|apply under;exact PHV|exact Hshift|apply under;exact PHB].
      eapply two_equal;[apply eq_reflexivity|exact Hcut|exact Hnum].
    + match goal with |-derives ?C _=>
        pose proof (premise C subst_above S (Succ B) (invoke Substitute [j;u;t;s]) 2 Natural [Var 3;Var 4]
          ltac:(cbn;lia) eq_refl (here _ _)) as HpredS;
        assert (Hpred:derives C (fact (up l T) (Succ (up l W)) Natural [Var 3;Var 4])) by
          (exact (ArithmeticModelCarrier.original_fact C (up l B) (up l W) (up l S) (up l T) Natural
            [Var 3;Var 4] (under _ _ _ PHC) (under _ _ _ PMS) (under _ _ _ PMT) HpredS))
      end.
      eapply ArithmeticSubstitutionTransportAbove.above;
        [apply under;exact PMT|exact Hnum|exact Hpred| |exact Hsub|apply under;exact PHX|exact Hshift|apply under;exact PHD|apply under;exact PHB].
      eapply left_equality;[exact Hcut|].
      exact (and_left _ _ _ (tests _ subst_above S (Succ B) (invoke Substitute [j;u;t;s]) (here _ _))).
Defined.
End ArithmeticSubstitutionTransportLeafSteps.
Print Assumptions ArithmeticSubstitutionTransportLeafSteps.sort_step.
Print Assumptions ArithmeticSubstitutionTransportLeafSteps.variable_step.
