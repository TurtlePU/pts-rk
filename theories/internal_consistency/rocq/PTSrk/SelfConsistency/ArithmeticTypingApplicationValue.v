(** Application type comparison inside EA. Function typing, argument
    readback, original substitution and result readback are each compared
    using already proved deductions, in that dependency order. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSubstitutionFunctionality
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionality ArithmeticTypingInversion ArithmeticTypingFunctionSyntax.
Module ArithmeticTypingApplicationValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticSubstitutionFunctionality.ArithmeticSubstitutionFunctionality
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionality.ArithmeticReadbackFunctionality
  ArithmeticTypingInversion.ArithmeticTypingInversion ArithmeticTypingFunctionSyntax.ArithmeticTypingFunctionSyntax.
Definition application_branch G V W R T k D f u A B U du s dc C Z
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (at_code V T (Succ V) f))
  (HF:derives G (fact T (Succ V) Typing [k;D;f;binary TPi A B]))
  (HR:derives G (fact T (Succ V) ReadN [k;u;du;U]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;U;B;s]))
  (HN:derives G (fact T (Succ V) ReadN [k;s;dc;C])) :
  branch typing_application G V R (Succ W) T (Succ V) (query Typing [k;D;binary TApp f u;Z]) (Eq C Z).
Proof.
  pose proof (push 15 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 15 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 15 V G _ HU) as Hunique;unfold raise in Hunique;rewrite at_rename in Hunique.
  pose proof (push 15 V G _ HF) as Hfunction;unfold raise in Hfunction;rewrite fact_rename in Hfunction.
  pose proof (push 15 V G _ HR) as Hread;unfold raise in Hread;rewrite fact_rename in Hread.
  pose proof (push 15 V G _ HS) as Hsub;unfold raise in Hsub;rewrite ArithmeticCheckerFacts.fact_rename in Hsub.
  pose proof (push 15 V G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal.
  cbn [map rename_term] in Hfunction,Hread,Hsub,Hnormal;rewrite binary_rename in Hfunction.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;D;binary TApp f u;Z] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;D;binary TApp f u;Z] 1 eq_refl (here _ _)) as HD;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;D;binary TApp f u;Z] 2 eq_refl (here _ _)) as HI;
    pose proof (argument Ctx typing_application R (Succ W) T (Succ V) (slot Typing)
      [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 6]
      [k;D;binary TApp f u;Z] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;D;binary TApp f u;Z])
      0 (slot Typing) [Var 0;Var 1;Var 2;binary TPi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl (here _ _)) as HSF;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;D;binary TApp f u;Z])
      7 (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as HSR;
    pose proof (recursive_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;D;binary TApp f u;Z])
      8 (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HSN;
    pose proof (external_premise Ctx typing_application R (Succ W) T (Succ V) (query Typing [k;D;binary TApp f u;Z])
      2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl (here _ _)) as HSS
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  match goal with |-derives ?Ctx _=>assert (EP:derives Ctx
    (Eq (binary TPi (up 15 A) (up 15 B)) (binary TPi (Var 4) (Var 5)))) end.
  { eapply use_at;[apply under;exact Hunique|apply under;exact Hfunction|].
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
Definition application_value G V W R T k D f u A B U du s dc C Z
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (at_code V T (Succ V) f))
  (HF:derives G (fact T (Succ V) Typing [k;D;f;binary TPi A B]))
  (HR:derives G (fact T (Succ V) ReadN [k;u;du;U]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;U;B;s]))
  (HN:derives G (fact T (Succ V) ReadN [k;s;dc;C]))
  (HK:derives G (fact T (Succ V) Typing [k;D;binary TApp f u;Z])) : derives G (Eq C Z).
Proof.
  eapply run;[|exact (typing_invert G TApp V R (Succ W) T (Succ V) k D _ Z HM HK)].
  split;[exact (application_branch G V W R T k D f u A B U du s dc C Z HL HM HU HF HR HS HN)|exact tt].
Defined.
End ArithmeticTypingApplicationValue.
Print Assumptions ArithmeticTypingApplicationValue.application_value.
