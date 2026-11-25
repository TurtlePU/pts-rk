(** Actual EA lookup values from the original zero/successor clauses. The
    recursive context functionality premise is later discharged by induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticLookupCases ArithmeticLookupFunctionSyntax ArithmeticShiftFunctionality.
Module ArithmeticLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticLookupCases.ArithmeticLookupCases ArithmeticLookupFunctionSyntax.ArithmeticLookupFunctionSyntax.
Definition zero_case G W T a b u z (HL:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Shift [Zero;b;u])) :
  branch lookup_zero G W T (Succ W) (invoke Lookup [binary GExtend a b;Zero;z]) (Eq z u).
Proof.
  unfold branch.
  pose proof (push 3 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HS) as Hshift;unfold raise in Hshift;rewrite fact_rename in Hshift;cbn [map] in Hshift.
  match goal with |-derives ?C _=>
    pose proof (details C false T (Succ W) a b Zero z (here _ _)) as HD;
    pose proof (shift_premise C false T (Succ W) (invoke Lookup [binary GExtend a b;Zero;z]) (here _ _)) as HC;
    assert (HF:derives C (fact (up 3 T) (Succ (up 3 W)) Shift [Zero;up 3 b;Var 2]))
      by (eapply three_equal;[apply eq_reflexivity|exact (and_left _ _ _ (and_right _ _ _ HD))|apply eq_reflexivity|exact HC]);
    assert (HE:derives C (Eq (Var 2) (up 3 u)))
      by (eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact Hmodel|exact HF|apply under;exact Hshift])
  end.
  eapply transitivity;[apply symmetry;exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))|exact HE].
Defined.
Definition zero_value G W T a b u z (HL:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Shift [Zero;b;u]))
  (HF:derives G (fact T (Succ W) Lookup [binary GExtend a b;Zero;z])) : derives G (Eq z u).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [lookup_zero;lookup_successor] G W T (Succ W)
    (invoke Lookup [binary GExtend a b;Zero;z]) (Eq z u)).
  split;[exact (zero_case G W T a b u z HL HS)|].
  split;[apply successor_rejects_zero|exact tt].
Defined.
Definition successor_case G W T a b k c u z (HL:derives G (model W T (Succ W)))
  (HU:derives G (at_code W T (Succ W) a))
  (HF:derives G (fact T (Succ W) Lookup [a;k;c]))
  (HS:derives G (fact T (Succ W) Shift [Zero;c;u])) :
  branch lookup_successor G W T (Succ W) (invoke Lookup [binary GExtend a b;Succ k;z]) (Eq z u).
Proof.
  unfold branch.
  pose proof (push 5 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HU) as Hunique;unfold raise in Hunique;rewrite at_rename in Hunique.
  pose proof (push 5 W G _ HF) as Hlookup;unfold raise in Hlookup;rewrite fact_rename in Hlookup;cbn [map] in Hlookup.
  pose proof (push 5 W G _ HS) as Hshift;unfold raise in Hshift;rewrite fact_rename in Hshift;cbn [map] in Hshift.
  match goal with |-derives ?C _=>
    pose proof (details C true T (Succ W) a b (Succ k) z (here _ _)) as HD;
    pose proof (lookup_premise C T (Succ W) (invoke Lookup [binary GExtend a b;Succ k;z]) (here _ _)) as Hchild;
    pose proof (shift_premise C true T (Succ W) (invoke Lookup [binary GExtend a b;Succ k;z]) (here _ _)) as Hchildshift;
    assert (Hindex:derives C (Eq (Var 2) (up 5 k)))
      by (eapply imp_elim;[apply arithmetic,successor_injective|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))]);
    assert (Hf:derives C (fact (up 5 T) (Succ (up 5 W)) Lookup [up 5 a;up 5 k;Var 3]))
      by (eapply three_equal;[eapply and_left;exact HD|exact Hindex|apply eq_reflexivity|exact Hchild]);
    assert (Hagree:derives C (Eq (up 5 c) (Var 3)))
      by (eapply at_unique;[apply under;exact Hunique|apply under;exact Hlookup|exact Hf]);
    assert (Hs:derives C (fact (up 5 T) (Succ (up 5 W)) Shift [Zero;up 5 c;Var 4]))
      by (eapply three_equal;[apply eq_reflexivity|apply symmetry;exact Hagree|apply eq_reflexivity|exact Hchildshift]);
    assert (HE:derives C (Eq (Var 4) (up 5 u)))
      by (eapply ArithmeticShiftFunctionality.shift_unique;[apply under;exact Hmodel|exact Hs|apply under;exact Hshift])
  end.
  eapply transitivity;[apply symmetry;exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))|exact HE].
Defined.
Definition successor_value G W T a b k c u z (HL:derives G (model W T (Succ W)))
  (HU:derives G (at_code W T (Succ W) a))
  (HF:derives G (fact T (Succ W) Lookup [a;k;c]))
  (HS:derives G (fact T (Succ W) Shift [Zero;c;u]))
  (HK:derives G (fact T (Succ W) Lookup [binary GExtend a b;Succ k;z])) : derives G (Eq z u).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HK|eapply and_right;exact HK].
  change (branches [lookup_zero;lookup_successor] G W T (Succ W)
    (invoke Lookup [binary GExtend a b;Succ k;z]) (Eq z u)).
  split;[apply zero_rejects_successor|].
  split;[exact (successor_case G W T a b k c u z HL HU HF HS)|exact tt].
Defined.
End ArithmeticLookupValues.
Print Assumptions ArithmeticLookupValues.zero_value.
Print Assumptions ArithmeticLookupValues.successor_value.
