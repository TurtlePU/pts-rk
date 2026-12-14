(** Compare each literal typing rule in two lookup-agreeing contexts. ReadN,
    original substitution, and the PTS product-rank rule are unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeDeductions ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticLookupFunctionality ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypingInversion ArithmeticBinaryConstructors ArithmeticReadbackFunctionality ArithmeticTypingFunctionSyntax ArithmeticCallCongruence ArithmeticProductRankFunctionality ArithmeticSubstitutionFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticTypedSourceComparisonSyntax ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceBinderAgreement.
Module ArithmeticTypedSourceComparisonValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticClauseFormula.ArithmeticClauseFormula.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport.
Import ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticLookupFunctionality.ArithmeticLookupFunctionality ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticTypingInversion.ArithmeticTypingInversion ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackFunctionality.ArithmeticReadbackFunctionality.
Import ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticProductRankFunctionality.ArithmeticProductRankFunctionality ArithmeticSubstitutionFunctionality.ArithmeticSubstitutionFunctionality.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePrefixAgreement.ArithmeticTypedSourcePrefixAgreement ArithmeticTypedSourceComparisonSyntax.ArithmeticTypedSourceComparisonSyntax.
Section Parameters.
Variable P : ArithmeticHereditaryNormalSetup.parameters.
Local Abbreviation W := (ArithmeticHereditaryNormalSetup.syntax_bound P).
Local Abbreviation R := (ArithmeticHereditaryNormalSetup.syntax_table P).
Local Abbreviation V := (ArithmeticHereditaryNormalSetup.normal_bound P).
Local Abbreviation T := (ArithmeticHereditaryNormalSetup.normal_table P).
Local Ltac move_agreement m M AG :=
 let H:=fresh "local_model" in let A:=fresh "local_agreement" in
 pose proof (push m V _ _ M) as H;unfold raise in H;rewrite conditions_rename in H;
 pose proof (push m V _ _ AG) as A;unfold raise in A;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in A.
Definition variable_branch G k D E a i A B (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HB:derives G (Le (Succ i) k))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;i]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Lookup [D;i;A])) :
  branch typing_variable G V R (Succ W) T (Succ V) (query Typing [k;E;unary TVar a;B]) (Eq A B).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  move_agreement 5 M AG.
  pose proof (push 5 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 5 V G _ HN) as Hnatural;unfold raise in Hnatural;rewrite ArithmeticCheckerFacts.fact_rename in Hnatural;cbn [map] in Hnatural.
  pose proof (push 5 V G _ HF) as Hlookup;unfold raise in Hlookup;rewrite ArithmeticCheckerFacts.fact_rename in Hlookup;cbn [map] in Hlookup.
  pose proof (push 5 V G _ HB) as HB0;unfold raise in HB0;cbn [rename_formula rename_term] in HB0.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;E;unary TVar a;B] 1 eq_refl (here _ _)) as HD;
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;E;unary TVar a;B] 2 eq_refl (here _ _)) as HI;
    pose proof (argument C typing_variable R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [k;E;unary TVar a;B] 3 eq_refl (here _ _)) as HO;
    pose proof (external_premise C typing_variable R (Succ W) T (Succ V) (query Typing [k;E;unary TVar a;B])
      0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (external_premise C typing_variable R (Succ W) T (Succ V) (query Typing [k;E;unary TVar a;B])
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
  eapply (ArithmeticTypedSourcePrefixAgreement.use_lookup _ (up_parameters 5 P) (up 5 k) (up 5 D) (up 5 E) (up 5 i));[apply under;exact local_agreement|apply under;exact HB0|apply under;exact Hlookup|].
  eapply transport;[|exact HS2].
  split;[exact HD|split;[apply symmetry;exact Hindex|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition variable_value G k D E a i A B
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HB:derives G (Le (Succ i) k))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [a;i]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Lookup [D;i;A]))
  (HK:derives G (fact T (Succ V) Typing [k;E;unary TVar a;B])) : derives G (Eq A B).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  eapply run;[|exact (typing_invert G TVar V R (Succ W) T (Succ V) k E a B HM HK)].
  split;[exact (variable_branch G k D E a i A B M AG HB HN HF)|exact tt].
Defined.

Definition lambda_branch G k D E a b A B da C
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HU:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P b))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HF:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;B])) :
  branch typing_lambda G V R (Succ W) T (Succ V) (query Typing [k;E;binary TLam a b;C])
    (Eq (binary TPi A B) C).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  move_agreement 11 M AG.
  pose proof (push 11 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 11 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 11 V G _ HU) as Hunique;unfold raise in Hunique;rewrite ArithmeticTypedSourceComparisonSyntax.at_rename in Hunique.
  pose proof (push 11 V G _ HR) as Hread;unfold raise in Hread;rewrite fact_rename in Hread;cbn [map] in Hread.
  pose proof (push 11 V G _ HF) as Hbody;unfold raise in Hbody;rewrite fact_rename in Hbody;cbn [map rename_term] in Hbody;rewrite binary_rename in Hbody.
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;E;binary TLam a b;C] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;E;binary TLam a b;C] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;E;binary TLam a b;C] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_lambda R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]
      [k;E;binary TLam a b;C] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V) (query Typing [k;E;binary TLam a b;C])
      1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise Ctx typing_lambda R (Succ W) T (Succ V) (query Typing [k;E;binary TLam a b;C])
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
  eapply ArithmeticTypedSourceComparisonSyntax.use_at;[apply under;exact Hunique|eapply ArithmeticTypedSourceBinderAgreement.extend;[apply under;exact local_model|apply under;exact local_agreement]|apply under;exact Hbody|].
  eapply transport;[|exact HS2].
  split;[apply successor;exact Hscope|split;[apply binary_equal;[exact HD|apply symmetry;exact EA]|]].
  split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition lambda_value G k D E a b A B da C
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HU:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P b))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HF:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;B]))
  (HK:derives G (fact T (Succ V) Typing [k;E;binary TLam a b;C])) :
  derives G (Eq (binary TPi A B) C).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  eapply run;[|exact (typing_invert G TLam V R (Succ W) T (Succ V) k E _ C HM HK)].
  split;[exact (lambda_branch G k D E a b A B da C M AG HU HR HF)|exact tt].
Defined.

Definition product_branch G k D E a b A da i j r iv jv rv C
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HUA:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P a)) (HUB:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P b))
  (HA:derives G (fact T (Succ V) Typing [k;D;a;unary TSort i]))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;unary TSort j]))
  (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [i;iv]))
  (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [j;jv]))
  (HNR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [r;rv]))
  (Hmax:derives G (ArithmeticCheckerFacts.fact R (Succ W) Maximum [Succ iv;jv;rv])) :
  branch typing_product G V R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C]) (Eq (unary TSort r) C).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  move_agreement 12 M AG.
  pose proof (push 12 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 12 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 12 V G _ HUA) as HU1;unfold raise in HU1;rewrite ArithmeticTypedSourceComparisonSyntax.at_rename in HU1.
  pose proof (push 12 V G _ HUB) as HU2;unfold raise in HU2;rewrite ArithmeticTypedSourceComparisonSyntax.at_rename in HU2.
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
      [k;E;binary TPi a b;C] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;E;binary TPi a b;C] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;E;binary TPi a b;C] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_product R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TPi (Var 2) (Var 3);unary TSort (Var 10)]
      [k;E;binary TPi a b;C] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      0 (slot Typing) [Var 0;Var 1;Var 2;unary TSort (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HSR;
    pose proof (recursive_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      2 (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);Var 3;unary TSort (Var 8)] ltac:(cbn;lia) eq_refl (here _ _)) as HS2;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HN1;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl (here _ _)) as HN2;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as HN3;
    pose proof (external_premise Ctx typing_product R (Succ W) T (Succ V) (query Typing [k;E;binary TPi a b;C])
      3 Maximum [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl (here _ _)) as HM2
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?Ctx _=>assert (EA:derives Ctx (Eq (up 12 A) (Var 4))) end.
  { eapply (readback_unique _ true);[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hread|].
    eapply transport;[|exact HSR].
    split;[exact Hscope|split;[eapply binary_first;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  match goal with |-derives ?Ctx _=>assert (EI:derives Ctx (Eq (up 12 i) (Var 6))) end.
  { eapply unary_injective;eapply ArithmeticTypedSourceComparisonSyntax.use_at;[apply under;exact HU1|apply under;exact local_agreement|apply under;exact Hann|].
    eapply transport;[|exact HS1].
    split;[exact Hscope|split;[exact HD|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]]. }
  match goal with |-derives ?Ctx _=>assert (EJ:derives Ctx (Eq (up 12 j) (Var 8))) end.
  { eapply unary_injective;eapply ArithmeticTypedSourceComparisonSyntax.use_at;[apply under;exact HU2|eapply ArithmeticTypedSourceBinderAgreement.extend;[apply under;exact local_model|apply under;exact local_agreement]|apply under;exact Hbody|].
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
Definition product_value G k D E a b A da i j r iv jv rv C
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HUA:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P a)) (HUB:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P b))
  (HA:derives G (fact T (Succ V) Typing [k;D;a;unary TSort i]))
  (HR:derives G (fact T (Succ V) ReadN [k;a;da;A]))
  (HB:derives G (fact T (Succ V) Typing [Succ k;binary GExtend D A;b;unary TSort j]))
  (HNI:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [i;iv]))
  (HNJ:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [j;jv]))
  (HNR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [r;rv]))
  (Hmax:derives G (ArithmeticCheckerFacts.fact R (Succ W) Maximum [Succ iv;jv;rv]))
  (HK:derives G (fact T (Succ V) Typing [k;E;binary TPi a b;C])) : derives G (Eq (unary TSort r) C).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  eapply run;[|exact (typing_invert G TPi V R (Succ W) T (Succ V) k E _ C HM HK)].
  split;[exact (product_branch G k D E a b A da i j r iv jv rv C M AG HUA HUB HA HR HB HNI HNJ HNR Hmax)|exact tt].
Defined.

Definition application_branch G k D E f u A B U du s dc C Z
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HU:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P f))
  (HF:derives G (fact T (Succ V) Typing [k;D;f;binary TPi A B]))
  (HR:derives G (fact T (Succ V) ReadN [k;u;du;U]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;U;B;s]))
  (HN:derives G (fact T (Succ V) ReadN [k;s;dc;C])) :
  branch typing_application G V R (Succ W) T (Succ V) (query Typing [k;E;binary TApp f u;Z]) (Eq C Z).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  move_agreement 15 M AG.
  pose proof (push 15 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 15 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 15 V G _ HU) as Hunique;unfold raise in Hunique;rewrite ArithmeticTypedSourceComparisonSyntax.at_rename in Hunique.
  pose proof (push 15 V G _ HF) as Hfunction;unfold raise in Hfunction;rewrite fact_rename in Hfunction.
  pose proof (push 15 V G _ HR) as Hread;unfold raise in Hread;rewrite fact_rename in Hread.
  pose proof (push 15 V G _ HS) as Hsub;unfold raise in Hsub;rewrite ArithmeticCheckerFacts.fact_rename in Hsub.
  pose proof (push 15 V G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal.
  cbn [map rename_term] in Hfunction,Hread,Hsub,Hnormal;rewrite binary_rename in Hfunction.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;E;binary TApp f u;Z] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;E;binary TApp f u;Z] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;E;binary TApp f u;Z] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;E;binary TApp f u;Z] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;E;binary TApp f u;Z])
      0 (slot Typing) [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) as HSF;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;E;binary TApp f u;Z])
      7 (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as HSR;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;E;binary TApp f u;Z])
      8 (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HSN;
    pose proof (external_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;E;binary TApp f u;Z])
      2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl (here _ _)) as HSS
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?Ctx _=>assert (EP:derives Ctx
    (Eq (binary TPi (up 15 A) (up 15 B)) (binary TPi (Var 4) (Var 5)))) end.
  { eapply ArithmeticTypedSourceComparisonSyntax.use_at;[apply under;exact Hunique|apply under;exact local_agreement|apply under;exact Hfunction|].
    eapply transport;[|exact HSF].
    split;[exact Hscope|split;[exact HD|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]]. }
  match goal with |-derives ?Ctx _=>assert (EU:derives Ctx (Eq (up 15 U) (Var 8))) end.
  { eapply (readback_unique _ true);[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hread|].
    eapply transport;[|exact HSR].
    split;[exact Hscope|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
  match goal with |-derives ?Ctx _=>assert (ES:derives Ctx (Eq (up 15 s) (Var 14))) end.
  { eapply substitution_unique;[apply under;exact Hsource|apply under;exact Hsub|].
    eapply transport;[|exact HSS].
    split;[apply eq_reflexivity|split;[apply symmetry;exact EU|]].
    split;[apply symmetry;eapply binary_second;exact EP|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[|exact HO].
  eapply (readback_unique _ true);[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hnormal|].
  eapply transport;[|exact HSN].
  split;[exact Hscope|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition application_value G k D E f u A B U du s dc C Z
  (M:derives G (conditions P)) (AG:derives G (agree P k D E))
  (HU:derives G (ArithmeticTypedSourceComparisonSyntax.at_code P f))
  (HF:derives G (fact T (Succ V) Typing [k;D;f;binary TPi A B]))
  (HR:derives G (fact T (Succ V) ReadN [k;u;du;U]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;U;B;s]))
  (HN:derives G (fact T (Succ V) ReadN [k;s;dc;C]))
  (HK:derives G (fact T (Succ V) Typing [k;E;binary TApp f u;Z])) : derives G (Eq C Z).
Proof.
  pose proof (original_model G P M) as HL;pose proof (normal_model G P M) as HM.
  eapply run;[|exact (typing_invert G TApp V R (Succ W) T (Succ V) k E _ Z HM HK)].
  split;[exact (application_branch G k D E f u A B U du s dc C Z M AG HU HF HR HS HN)|exact tt].
Defined.

End Parameters.
End ArithmeticTypedSourceComparisonValues.
Print Assumptions ArithmeticTypedSourceComparisonValues.variable_value.
Print Assumptions ArithmeticTypedSourceComparisonValues.product_value.
Print Assumptions ArithmeticTypedSourceComparisonValues.lambda_value.
Print Assumptions ArithmeticTypedSourceComparisonValues.application_value.
