(** The three binary typing clauses discharge their smaller-subject
    functionality premises. The clause metadata only selects literal syntax;
    every comparison is an actual EA deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticFactTransport ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticTypingFunctionSyntax ArithmeticTypingLambdaValue ArithmeticTypingProductValue ArithmeticTypingApplicationValue.
Module ArithmeticTypingNodeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax ArithmeticTypingLambdaValue.ArithmeticTypingLambdaValue
  ArithmeticTypingProductValue.ArithmeticTypingProductValue ArithmeticTypingApplicationValue.ArithmeticTypingApplicationValue.
Definition clause q:=match q with PiNode=>typing_product|LamNode=>typing_lambda|AppNode=>typing_application end.
Definition output q:=match q with PiNode=>unary TSort (Var 10)|LamNode=>binary TPi (Var 4) (Var 5)|AppNode=>Var 6 end.
Definition locals q:=match q with PiNode=>12|LamNode=>11|AppNode=>15 end.
Definition arguments q:=[Var 0;Var 1;binary (tag q) (Var 2) (Var 3);output q].
Lemma local_size q : local_count (body (clause q))=locals q.
Proof. destruct q;reflexivity. Qed.
Lemma head_exact q : head (body (clause q))=query Typing (arguments q).
Proof. destruct q;reflexivity. Qed.
Definition node_step G q V W R T k D t A B
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) t))
  (HK:derives G (fact T (Succ V) Typing [k;D;t;B])) :
  branch (clause q) G V R (Succ W) T (Succ V) (query Typing [k;D;t;A]) (Eq A B).
Proof.
  set (m:=locals q).
  pose proof (push m V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push m V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch;rewrite local_size;fold m;unfold raise;cbn [rename_formula].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 1 (head_exact q) (here _ _)) as HD;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 2 (head_exact q) (here _ _)) as HI;
    pose proof (argument Ctx (clause q) R (Succ W) T (Succ V) (slot Typing) (arguments q)
      [k;D;t;A] 3 (head_exact q) (here _ _)) as HO
  end.
  cbn [arguments nth] in Hscope,HD,HI,HO;rewrite local_size in Hscope,HD,HI,HO;fold m in Hscope,HD,HI,HO.
  match goal with |-derives ?Ctx _=>
    assert (HF:derives Ctx (fact (up m T) (Succ (up m V)) Typing
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);up m B]))
      by (eapply transport;[|apply under;exact Hother];
        split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HD|
          split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]]);
    assert (HU1:derives Ctx (at_code (up m V) (up m T) (Succ (up m V)) (Var 2)))
      by (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]]);
    assert (HU2:derives Ctx (at_code (up m V) (up m T) (Succ (up m V)) (Var 3)))
      by (eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply second_bound]])
  end.
  eapply transitivity;[apply symmetry;exact HO|].
  destruct q.
  - eapply product_value;[apply under;exact Hsource|apply under;exact Hmodel|exact HU1|exact HU2| | | | | | | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_product R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply lambda_value;[apply under;exact Hsource|apply under;exact Hmodel|exact HU2| | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 5 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) end.
  - eapply application_value;[apply under;exact Hsource|apply under;exact Hmodel|exact HU1| | | | |exact HF].
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 0 (slot Typing) [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 7 (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (external_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl (here _ _)) end.
    + match goal with |-derives ?Ctx _=>exact (recursive_premise Ctx typing_application R (Succ W) T (Succ V)
        (query Typing [k;D;t;A]) 8 (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) end.
Defined.
End ArithmeticTypingNodeSteps.
Print Assumptions ArithmeticTypingNodeSteps.node_step.
