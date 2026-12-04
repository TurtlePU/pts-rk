(** Product type comparison inside EA. Readback identifies the binder
    domain, smaller subjects identify both input ranks, and the original
    encoded Maximum relation identifies the resulting sort code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionality ArithmeticTypingInversion ArithmeticTypingFunctionSyntax
  ArithmeticProductRankFunctionality.
Module ArithmeticTypingProductValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionality.ArithmeticReadbackFunctionality
  ArithmeticTypingInversion.ArithmeticTypingInversion ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax
  ArithmeticProductRankFunctionality.ArithmeticProductRankFunctionality.
Definition product_branch G V W R T k D a b A da i j r iv jv rv C
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HUA:derives G (at_code V T (Succ V) a)) (HUB:derives G (at_code V T (Succ V) b))
  (HA:derives G (fact T (Succ V) Typing [k;D;a;unary TSort i]))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;unary TSort j]))
  (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [i;iv]))
  (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [j;jv]))
  (HNR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [r;rv]))
  (Hmax:derives G (ArithmeticCheckerFacts.fact R (Succ W) Maximum [Succ iv;jv;rv])) :
  branch typing_product G V R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C]) (Eq (unary TSort r) C).
Proof.
  pose proof (push 12 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 12 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 12 V G _ HUA) as HU1;unfold raise in HU1;rewrite at_rename in HU1.
  pose proof (push 12 V G _ HUB) as HU2;unfold raise in HU2;rewrite at_rename in HU2.
  pose proof (push 12 V G _ HA) as Hann;unfold raise in Hann;rewrite fact_rename in Hann.
  pose proof (push 12 V G _ HR) as Hread;unfold raise in Hread;rewrite fact_rename in Hread.
  pose proof (push 12 V G _ HB) as Hbody;unfold raise in Hbody;rewrite fact_rename in Hbody.
  pose proof (push 12 V G _ HNI) as Hnat1;unfold raise in Hnat1;rewrite ArithmeticCheckerFacts.fact_rename in Hnat1.
  pose proof (push 12 V G _ HNJ) as Hnat2;unfold raise in Hnat2;rewrite ArithmeticCheckerFacts.fact_rename in Hnat2.
  pose proof (push 12 V G _ HNR) as Hnat3;unfold raise in Hnat3;rewrite ArithmeticCheckerFacts.fact_rename in Hnat3.
  pose proof (push 12 V G _ Hmax) as Hmaximum;unfold raise in Hmaximum;rewrite ArithmeticCheckerFacts.fact_rename in Hmaximum.
  cbn [map rename_term] in Hann,Hread,Hbody,Hnat1,Hnat2,Hnat3,Hmaximum.
  rewrite unary_rename in Hann;rewrite binary_rename,unary_rename in Hbody.
  unfold branch,raise;cbn [rename_formula];rewrite unary_rename.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;D;binary TPi a b;C] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;D;binary TPi a b;C] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;D;binary TPi a b;C] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;D;binary TPi a b;C] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      0 (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HSR;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      2 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)] ltac:(cbn;lia) eq_refl (here _ _)) as HS2;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HN1;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) as HN2;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as HN3;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;D;binary TPi a b;C])
      3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as HM2
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?Ctx _=>assert (EA:derives Ctx (Eq (up 12 A) (Var 4))) end.
  { eapply (readback_unique _ true);[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hread|].
    eapply transport;[|exact HSR].
    split;[exact Hscope|split;[eapply binary_first;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  match goal with |-derives ?Ctx _=>assert (EI:derives Ctx (Eq (up 12 i) (Var 6))) end.
  { eapply unary_injective;eapply use_at;[apply under;exact HU1|apply under;exact Hann|].
    eapply transport;[|exact HS1].
    split;[exact Hscope|split;[exact HD|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]]. }
  match goal with |-derives ?Ctx _=>assert (EJ:derives Ctx (Eq (up 12 j) (Var 8))) end.
  { eapply unary_injective;eapply use_at;[apply under;exact HU2|apply under;exact Hbody|].
    eapply transport;[|exact HS2].
    split;[apply successor;exact Hscope|split;[apply binary_equal;[exact HD|apply symmetry;exact EA]|]].
    split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[|exact HO].
  apply pair_equal;[apply eq_reflexivity|].
  eapply product_rank_unique;[apply under;exact Hsource|apply under;exact Hnat1|
    apply under;exact Hnat2|apply under;exact Hnat3|apply under;exact Hmaximum| | |exact HN3|exact HM2].
  - eapply transport;[|exact HN1].
    split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]].
  - eapply transport;[|exact HN2].
    split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition product_value G V W R T k D a b A da i j r iv jv rv C
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HUA:derives G (at_code V T (Succ V) a)) (HUB:derives G (at_code V T (Succ V) b))
  (HA:derives G (fact T (Succ V) Typing [k;D;a;unary TSort i]))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;unary TSort j]))
  (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [i;iv]))
  (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [j;jv]))
  (HNR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [r;rv]))
  (Hmax:derives G (ArithmeticCheckerFacts.fact R (Succ W) Maximum [Succ iv;jv;rv]))
  (HK:derives G (fact T (Succ V) Typing [k;D;binary TPi a b;C])) : derives G (Eq (unary TSort r) C).
Proof.
  eapply run;[|exact (typing_invert G TPi V R (Succ W) T (Succ V) k D _ C HM HK)].
  split;[exact (product_branch G V W R T k D a b A da i j r iv jv rv C HL HM HUA HUB HA HR HB HNI HNJ HNR Hmax)|exact tt].
Defined.
End ArithmeticTypingProductValue.
Print Assumptions ArithmeticTypingProductValue.product_value.
