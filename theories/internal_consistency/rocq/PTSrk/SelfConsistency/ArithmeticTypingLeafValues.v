(** Leaf type comparison uses the actual original numeral and context
    lookup functionality, with both models and all guards retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticNaturalFunctionality ArithmeticLookupFunctionality ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion.
Module ArithmeticTypingLeafValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticLookupFunctionality.ArithmeticLookupFunctionality
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingInversion.ArithmeticTypingInversion.
Definition sort_branch G V R m T n k D a B :
  branch typing_sort G V R m T n (query Typing [k;D;unary TSort a;B]) (Eq (unary TSort (nc 0)) B).
Proof.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    exact (argument C typing_sort R m T n (slot Typing)
      [Var 0;Var 1;unary TSort (Var 2);unary TSort (nc 0)] [k;D;unary TSort a;B] 3 eq_refl (here _ _))
  end.
Defined.
Definition sort_value G V R m T n k D a B (HM:derives G (model V R m T n))
  (HF:derives G (fact T n Typing [k;D;unary TSort a;B])) : derives G (Eq (unary TSort (nc 0)) B).
Proof.
  eapply run;[|exact (typing_invert G TSort V R m T n k D a B HM HF)].
  split;[apply sort_branch|exact tt].
Defined.
Definition variable_branch G V W R T k D a i A B (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;i]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Lookup [D;i;A])) :
  branch typing_variable G V R (Succ W) T (Succ V) (query Typing [k;D;unary TVar a;B]) (Eq A B).
Proof.
  pose proof (push 5 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 5 V G _ HN) as Hnatural;unfold raise in Hnatural;rewrite ArithmeticCheckerFacts.fact_rename in Hnatural;cbn [map] in Hnatural.
  pose proof (push 5 V G _ HF) as Hlookup;unfold raise in Hlookup;rewrite ArithmeticCheckerFacts.fact_rename in Hlookup;cbn [map] in Hlookup.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;D;unary TVar a;B] 1 eq_refl (here _ _)) as HD;
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;D;unary TVar a;B] 2 eq_refl (here _ _)) as HI;
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;D;unary TVar a;B] 3 eq_refl (here _ _)) as HO;
    pose proof (external_premise C typing_variable R (Succ W) T (Succ V) (query Typing [k;D;unary TVar a;B])
      0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (external_premise C typing_variable R (Succ W) T (Succ V) (query Typing [k;D;unary TVar a;B])
      1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS2
  end.
  cbn [nth] in HI;unfold up in HI;rewrite unary_rename in HI.
  match goal with |-derives ?C _=>
    assert (Hindex:derives C (Eq (up 5 i) (Var 3)))
  end.
  { eapply natural_unique;[apply under;exact Hsource|apply under;exact Hnatural|].
    eapply transport;[|exact HS1].
    split;[eapply unary_injective;exact HI|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[|exact HO].
  eapply lookup_unique;[apply under;exact Hsource|apply under;exact Hlookup|].
  eapply transport;[|exact HS2].
  split;[exact HD|split;[apply symmetry;exact Hindex|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition variable_value G V W R T k D a i A B
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;i]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Lookup [D;i;A]))
  (HK:derives G (fact T (Succ V) Typing [k;D;unary TVar a;B])) : derives G (Eq A B).
Proof.
  eapply run;[|exact (typing_invert G TVar V R (Succ W) T (Succ V) k D a B HM HK)].
  split;[exact (variable_branch G V W R T k D a i A B HL HN HF)|exact tt].
Defined.
End ArithmeticTypingLeafValues.
Print Assumptions ArithmeticTypingLeafValues.sort_value.
Print Assumptions ArithmeticTypingLeafValues.variable_value.
