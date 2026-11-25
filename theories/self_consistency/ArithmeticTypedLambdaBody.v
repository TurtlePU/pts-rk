(** A typed lambda with normal annotation exposes its body at the literal
    product type. The annotation equality is derived by normal readback;
    no conversion rule or typing premise is added. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion ArithmeticNormalReadIdentity.
Module ArithmeticTypedLambdaBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingInversion.ArithmeticTypingInversion ArithmeticNormalReadIdentity.ArithmeticNormalReadIdentity.
Definition result V T k D Ann body A B:=And (Eq Ann A)
 (fact T (Succ V) Typing [Succ k;binary GExtend D A;body;B]).
Lemma result_bounded V T k D Ann body A B : bounded (result V T k D Ann body A B).
Proof. apply bounded_and;[constructor|apply ArithmeticCheckerFacts.ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma result_rename V T k D Ann body A B f : rename_formula f (result V T k D Ann body A B)=
 result (rename_term f V) (rename_term f T) (rename_term f k) (rename_term f D)
 (rename_term f Ann) (rename_term f body) (rename_term f A) (rename_term f B).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite binary_rename;reflexivity. Qed.
Lemma result_subst V T k D Ann body A B f : subst_formula f (result V T k D Ann body A B)=
 result (subst_term f V) (subst_term f T) (subst_term f k) (subst_term f D)
 (subst_term f Ann) (subst_term f body) (subst_term f A) (subst_term f B).
Proof. unfold result,ArithmeticNormalizedFacts.fact,ArithmeticNormalizedProgram.query;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition lambda_branch G V R m T k D Ann body A B
 (HM:derives G (model V R m T (Succ V)))
 (HN:derives G (fact T (Succ V) Normal [k;Ann])) :
 branch typing_lambda G V R m T (Succ V)
 (query Typing [k;D;binary TLam Ann body;binary TPi A B]) (result V T k D Ann body A B).
Proof.
 pose proof (push 11 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 11 V G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C typing_lambda R m T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
  [k;D;binary TLam Ann body;binary TPi A B] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C typing_lambda R m T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
  [k;D;binary TLam Ann body;binary TPi A B] 1 eq_refl (here _ _)) as HD;
 pose proof (argument C typing_lambda R m T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
  [k;D;binary TLam Ann body;binary TPi A B] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C typing_lambda R m T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
  [k;D;binary TLam Ann body;binary TPi A B] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C typing_lambda R m T (Succ V)
  (query Typing [k;D;binary TLam Ann body;binary TPi A B]) 1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4]
  ltac:(cbn;lia) eq_refl (here _ _)) as HR;
 pose proof (recursive_premise C typing_lambda R m T (Succ V)
  (query Typing [k;D;binary TLam Ann body;binary TPi A B]) 5 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;Var 5]
  ltac:(cbn;lia) eq_refl (here _ _)) as HB
 end.
 cbn [nth] in HI,HO;unfold up in HI,HO;rewrite binary_rename in HI,HO.
 apply and_intro.
 - eapply transitivity;[|eapply binary_first;exact HO].
   eapply (readback_identity _ true);[apply under;exact PM|apply under;exact PN|].
   eapply transport;[|exact HR].
   split;[exact HK|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HB].
   split;[apply successor;exact HK|split;[apply binary_equal;[exact HD|eapply binary_first;exact HO]|]].
   split;[eapply binary_second;exact HI|split;[eapply binary_second;exact HO|exact tt]].
Defined.
Definition body G V R m T k D Ann t A B
 (HM:derives G (model V R m T (Succ V)))
 (HN:derives G (fact T (Succ V) Normal [k;Ann]))
 (HF:derives G (fact T (Succ V) Typing [k;D;binary TLam Ann t;binary TPi A B])) :
 derives G (result V T k D Ann t A B).
Proof.
 eapply run;[|exact (typing_invert G TLam V R m T (Succ V) k D _ (binary TPi A B) HM HF)].
 split;[exact (lambda_branch G V R m T k D Ann t A B HM HN)|exact tt].
Defined.
End ArithmeticTypedLambdaBody.
Print Assumptions ArithmeticTypedLambdaBody.body.
