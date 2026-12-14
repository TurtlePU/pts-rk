(** One actual EA comparison for the three binary weak-readback clauses.
    Child uniqueness is supplied as the smaller-certificate induction result;
    both child facts are recovered from the literal second clause. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.
Module ArithmeticReadbackNodeAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition pair_branch G q V R m T k a b da db A B e v
  (HU:derives G (one_at (first_normal q) V T (Succ V) da)) (HV:derives G (one_at true V T (Succ V) db))
  (HA:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op (first_normal q)) [k;a;da;A]))
  (HB:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [next q k;b;db;B])) :
  branch (clause q) G V R m T (Succ V) (query (op (normal q)) [k;binary (tag q) a b;e;v])
    (Eq (binary (tag q) A B) v).
Proof.
  pose proof (push 7 V G _ HU) as HuniqueA;unfold raise in HuniqueA;rewrite one_rename in HuniqueA.
  pose proof (push 7 V G _ HV) as HuniqueB;unfold raise in HuniqueB;rewrite one_rename in HuniqueB.
  pose proof (push 7 V G _ HA) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push 7 V G _ HB) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond;rewrite next_rename in Hsecond.
  unfold branch;rewrite local_size;unfold raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;binary (tag q) a b;e;v] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;binary (tag q) a b;e;v] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) R m T (Succ V) (slot (op (normal q))) (arguments q)
      [k;binary (tag q) a b;e;v] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q R m T (Succ V)
      (query (op (normal q)) [k;binary (tag q) a b;e;v]) (here _ _)) as HS1;
    pose proof (second_premise C q R m T (Succ V)
      (query (op (normal q)) [k;binary (tag q) a b;e;v]) (here _ _)) as HS2
  end.
  cbn [arguments nth] in Hscope,HI,HO;rewrite local_size in Hscope,HI,HO.
  unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?C _=>assert (HEA:derives C (Eq (up 7 A) (Var 5)));
    [|assert (HEB:derives C (Eq (up 7 B) (Var 6)))] end.
  - eapply use_one;[apply under;exact HuniqueA|apply under;exact Hfirst|].
    eapply transport;[|exact HS1].
    split;[exact Hscope|split;[eapply binary_first;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
  - eapply use_one;[apply under;exact HuniqueB|apply under;exact Hsecond|].
    eapply transport;[|exact HS2].
    split;[apply next_equal;exact Hscope|split;[eapply binary_second;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
  - eapply transitivity;[apply binary_equal;[exact HEA|exact HEB]|exact HO].
Defined.
End ArithmeticReadbackNodeAgreement.
Print Assumptions ArithmeticReadbackNodeAgreement.pair_branch.
