(** Lambda type comparison: first identify the normalized domain by
    readback uniqueness, then compare bodies in the same extended context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionality ArithmeticTypingInversion ArithmeticTypingFunctionSyntax.
Module ArithmeticTypingLambdaValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionality.ArithmeticReadbackFunctionality ArithmeticTypingInversion.ArithmeticTypingInversion
  ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax.
Definition lambda_branch G V W R T k D a b A B da C
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (at_code V T (Succ V) b))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HF:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;B])) :
  branch typing_lambda G V R (Succ W) T (Succ V) (query Typing [k;D;binary TLam a b;C])
    (Eq (binary TPi A B) C).
Proof.
  pose proof (push 11 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 11 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 11 V G _ HU) as Hunique;unfold raise in Hunique;rewrite at_rename in Hunique.
  pose proof (push 11 V G _ HR) as Hread;unfold raise in Hread;rewrite fact_rename in Hread;cbn [map] in Hread.
  pose proof (push 11 V G _ HF) as Hbody;unfold raise in Hbody;rewrite fact_rename in Hbody;cbn [map rename_term] in Hbody;rewrite binary_rename in Hbody.
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;D;binary TLam a b;C] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;D;binary TLam a b;C] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;D;binary TLam a b;C] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;D;binary TLam a b;C] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V) (query Typing [k;D;binary TLam a b;C])
      1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V) (query Typing [k;D;binary TLam a b;C])
      5 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5]
      ltac:(cbn;lia) eq_refl (here _ _)) as HS2
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?Ctx _=>
    assert (EA:derives Ctx (Eq (up 11 A) (Var 4)))
  end.
  { eapply (readback_unique _ true);[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hread|].
    eapply transport;[|exact HS1].
    split;[exact Hscope|split;[eapply binary_first;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[|exact HO].
  apply binary_equal;[exact EA|].
  eapply use_at;[apply under;exact Hunique|apply under;exact Hbody|].
  eapply transport;[|exact HS2].
  split;[apply successor;exact Hscope|split;[apply binary_equal;[exact HD|apply symmetry;exact EA]|]].
  split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition lambda_value G V W R T k D a b A B da C
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (at_code V T (Succ V) b))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HF:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;B]))
  (HK:derives G (fact T (Succ V) Typing [k;D;binary TLam a b;C])) :
  derives G (Eq (binary TPi A B) C).
Proof.
  eapply run;[|exact (typing_invert G TLam V R (Succ W) T (Succ V) k D _ C HM HK)].
  split;[exact (lambda_branch G V W R T k D a b A B da C HL HM HU HR HF)|exact tt].
Defined.
End ArithmeticTypingLambdaValue.
Print Assumptions ArithmeticTypingLambdaValue.lambda_value.
