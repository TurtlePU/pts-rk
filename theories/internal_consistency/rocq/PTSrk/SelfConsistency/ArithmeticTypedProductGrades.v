(** The old product classifier forces the rank decrease used by hereditary
    substitution. All typing, numeral, readback and Maximum reasoning is
    performed in EA over the literal original finite relations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion ArithmeticTypingFunctionality ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality ArithmeticNormalReadIdentity.
Module ArithmeticTypedProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingInversion.ArithmeticTypingInversion ArithmeticTypingFunctionality.ArithmeticTypingFunctionality ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.ArithmeticMaximumFunctionality ArithmeticNormalReadIdentity.ArithmeticNormalReadIdentity.
Definition bounds av bv cv:=And (Le (Succ av) cv) (Le bv cv).
Lemma bounds_rename av bv cv f : rename_formula f (bounds av bv cv)=bounds (rename_term f av) (rename_term f bv) (rename_term f cv).
Proof. reflexivity. Qed.
Definition product_branch G V W R T k D A B a b c av bv cv
 (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (HM:derives G (model V R (Succ W) T (Succ V)))
 (HNA:derives G (fact T (Succ V) Normal [k;A]))
 (HA:derives G (fact T (Succ V) Typing [k;D;A;unary TSort a]))
 (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;B;unary TSort b]))
 (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;av]))
 (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [b;bv]))
 (HNC:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [c;cv])) :
 branch typing_product G V R (Succ W) T (Succ V)
 (query Typing [k;D;binary TPi A B;unary TSort c]) (bounds av bv cv).
Proof.
 pose proof (push 12 V G _ HL) as PHL;unfold raise in PHL;rewrite ArithmeticCheckerFacts.model_rename in PHL.
 pose proof (push 12 V G _ HM) as PHM;unfold raise in PHM;rewrite model_rename in PHM.
 pose proof (push 12 V G _ HNA) as PHNA;unfold raise in PHNA;rewrite fact_rename in PHNA.
 pose proof (push 12 V G _ HA) as PHA;unfold raise in PHA;rewrite fact_rename in PHA.
 pose proof (push 12 V G _ HB) as PHB;unfold raise in PHB;rewrite fact_rename in PHB.
 pose proof (push 12 V G _ HNI) as PHNI;unfold raise in PHNI;rewrite ArithmeticCheckerFacts.fact_rename in PHNI.
 pose proof (push 12 V G _ HNJ) as PHNJ;unfold raise in PHNJ;rewrite ArithmeticCheckerFacts.fact_rename in PHNJ.
 pose proof (push 12 V G _ HNC) as PHNC;unfold raise in PHNC;rewrite ArithmeticCheckerFacts.fact_rename in PHNC.
 cbn [map rename_term] in PHNA,PHA,PHB,PHNI,PHNJ,PHNC.
 rewrite unary_rename in PHA;rewrite binary_rename,unary_rename in PHB.
 unfold branch,raise;rewrite bounds_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C typing_product R (Succ W) T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
  [k;D;binary TPi A B;unary TSort c] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C typing_product R (Succ W) T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
  [k;D;binary TPi A B;unary TSort c] 1 eq_refl (here _ _)) as HD;
 pose proof (argument C typing_product R (Succ W) T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
  [k;D;binary TPi A B;unary TSort c] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C typing_product R (Succ W) T (Succ V) (slot Typing)
  [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
  [k;D;binary TPi A B;unary TSort c] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 0 (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 6)]
  ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
 pose proof (recursive_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4]
  ltac:(cbn;lia) eq_refl (here _ _)) as HSR;
 pose proof (recursive_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 2 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)]
  ltac:(cbn;lia) eq_refl (here _ _)) as HS2;
 pose proof (external_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 0 Natural [Var 6;Var 7]
  ltac:(cbn;lia) eq_refl (here _ _)) as HN1;
 pose proof (external_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 1 Natural [Var 8;Var 9]
  ltac:(cbn;lia) eq_refl (here _ _)) as HN2;
 pose proof (external_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 2 Natural [Var 10;Var 11]
  ltac:(cbn;lia) eq_refl (here _ _)) as HN3;
 pose proof (external_premise C typing_product R (Succ W) T (Succ V)
  (query Typing [k;D;binary TPi A B;unary TSort c]) 3 Maximum [Succ (Var 7);Var 9;Var 11]
  ltac:(cbn;lia) eq_refl (here _ _)) as HMAX
 end.
 cbn [nth] in HI,HO;unfold up in HI,HO;rewrite binary_rename in HI;rewrite unary_rename in HO.
 match goal with |-derives ?C _=>assert (EA:derives C (Eq (up 12 A) (Var 4))) end.
 { eapply (readback_identity _ true);[apply under;exact PHM|apply under;exact PHNA|].
   eapply transport;[|exact HSR].
   split;[exact HK|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (EI:derives C (Eq (up 12 a) (Var 6))) end.
 { eapply grade_unique;[apply under;exact PHL|apply under;exact PHM|apply under;exact PHA|].
   eapply transport;[|exact HS1].
   split;[exact HK|split;[exact HD|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (EJ:derives C (Eq (up 12 b) (Var 8))) end.
 { eapply grade_unique;[apply under;exact PHL|apply under;exact PHM|apply under;exact PHB|].
   eapply transport;[|exact HS2].
   split;[apply successor;exact HK|split;[apply binary_equal;[exact HD|apply symmetry;exact EA]|]].
   split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]. }
 match goal with |-derives ?C _=>assert (EAV:derives C (Eq (up 12 av) (Var 7))) end.
 { eapply natural_unique;[apply under;exact PHL|apply under;exact PHNI|].
   eapply transport;[|exact HN1];split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]. }
 match goal with |-derives ?C _=>assert (EBV:derives C (Eq (up 12 bv) (Var 9))) end.
 { eapply natural_unique;[apply under;exact PHL|apply under;exact PHNJ|].
   eapply transport;[|exact HN2];split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]]. }
 match goal with |-derives ?C _=>assert (ECV:derives C (Eq (up 12 cv) (Var 11))) end.
 { eapply natural_unique;[apply under;exact PHL|apply under;exact PHNC|].
   eapply transport;[|exact HN3];split;[eapply unary_injective;exact HO|split;[apply eq_reflexivity|exact tt]]. }
 match goal with |-derives ?C _=>pose proof (maximum_view C _ _ _ (Succ (Var 7)) (Var 9) (Var 11) (under _ _ _ PHL) HMAX) as HV end.
 apply and_intro.
 - eapply right_equality;[apply symmetry;exact ECV|].
   eapply left_equality;[apply symmetry,successor;exact EAV|eapply and_left;exact HV].
 - eapply right_equality;[apply symmetry;exact ECV|].
   eapply left_equality;[apply symmetry;exact EBV|eapply and_left;eapply and_right;exact HV].
Defined.
Definition product_bounds G V W R T k D A B a b c av bv cv
 (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (HM:derives G (model V R (Succ W) T (Succ V)))
 (HNA:derives G (fact T (Succ V) Normal [k;A]))
 (HA:derives G (fact T (Succ V) Typing [k;D;A;unary TSort a]))
 (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;B;unary TSort b]))
 (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;av]))
 (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [b;bv]))
 (HNC:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [c;cv]))
 (HP:derives G (fact T (Succ V) Typing [k;D;binary TPi A B;unary TSort c])) : derives G (bounds av bv cv).
Proof.
 eapply run;[|exact (typing_invert G TPi V R (Succ W) T (Succ V) k D _ (unary TSort c) HM HP)].
 split;[exact (product_branch G V W R T k D A B a b c av bv cv HL HM HNA HA HB HNI HNJ HNC)|exact tt].
Defined.
Definition rank_bound G av bv cv r (HB:derives G (bounds av bv cv)) (HR:derives G (Le cv r)) : derives G (bounds av bv r).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact HB|exact HR]|eapply transitive;[eapply and_right;exact HB|exact HR]]. Defined.
Definition predecessor G av bv q (HB:derives G (bounds av bv (Succ q))) : derives G (Le av q).
Proof. apply reflects;eapply and_left;exact HB. Defined.
End ArithmeticTypedProductGrades.
Print Assumptions ArithmeticTypedProductGrades.product_bounds.
Print Assumptions ArithmeticTypedProductGrades.rank_bound.
Print Assumptions ArithmeticTypedProductGrades.predecessor.
