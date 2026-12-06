(** The sort/variable branches of auxiliary typing functionality.
    Their original numeric and lookup guards are extracted from the literal
    clauses, rather than reconstructed from an assumed native typing tree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHornProofs
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingLeafValues.
Module ArithmeticTypingLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingLeafValues.ArithmeticTypingLeafValues.
Definition tag (variable:bool):=if variable then TVar else TSort.
Definition clause (variable:bool):=if variable then typing_variable else typing_sort.
Definition output (variable:bool):=if variable then Var 4 else unary TSort (nc 0).
Definition locals (variable:bool):=if variable then 5 else 4.
Definition arguments variable:=[Var 0;Var 1;unary (tag variable) (Var 2);output variable].
Lemma local_size variable : local_count (body (clause variable))=locals variable.
Proof. destruct variable;reflexivity. Qed.
Lemma head_exact variable : head (body (clause variable))=query Typing (arguments variable).
Proof. destruct variable;reflexivity. Qed.
Definition leaf_step G variable V W R T k D t A B
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HK:derives G (fact T (Succ V) Typing [k;D;t;B])) :
  branch (clause variable) G V R (Succ W) T (Succ V) (query Typing [k;D;t;A]) (Eq A B).
Proof.
  set (m:=locals variable).
  pose proof (push m V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;fold m;unfold raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 0 (head_exact variable) (here _ _)) as Hscope;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 1 (head_exact variable) (here _ _)) as HD;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 2 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) R (Succ W) T (Succ V) (slot Typing) (arguments variable)
      [k;D;t;A] 3 (head_exact variable) (here _ _)) as HO
  end.
  cbn [arguments nth] in Hscope,HD,HI,HO;rewrite local_size in Hscope,HD,HI,HO;fold m in Hscope,HD,HI,HO.
  match goal with |-derives ?C _=>
    assert (HF:derives C (fact (up m T) (Succ (up m V)) Typing
      [Var 0;Var 1;unary (tag variable) (Var 2);up m B]))
      by (eapply transport;[|apply under;exact Hother];
        split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HD|
          split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]])
  end.
  eapply transitivity;[apply symmetry;exact HO|].
  destruct variable.
  - eapply variable_value;[apply under;exact Hsource|apply under;exact Hmodel| | |exact HF].
    + match goal with |-derives ?C _=>exact (external_premise C typing_variable R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?C _=>exact (external_premise C typing_variable R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply sort_value;[apply under;exact Hmodel|exact HF].
Defined.
End ArithmeticTypingLeafSteps.
Print Assumptions ArithmeticTypingLeafSteps.leaf_step.
