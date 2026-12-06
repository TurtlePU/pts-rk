(** Full original context-lookup functionality inside EA. Strong induction on
    the context code discharges the recursive premise; the index is quantified. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticLookupCases
  ArithmeticLookupFunctionSyntax ArithmeticLookupValues.
Module ArithmeticLookupFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallArguments.ArithmeticCallArguments ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLookupCases.ArithmeticLookupCases
  ArithmeticLookupFunctionSyntax.ArithmeticLookupFunctionSyntax ArithmeticLookupValues.ArithmeticLookupValues.
Lemma three t : shift_term (shift_term (shift_term t))=up 3 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_case G step W T x k u v (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HK:derives G (fact T (Succ W) Lookup [x;k;v])) :
  branch (clause step) G W T (Succ W) (invoke Lookup [x;k;u]) (Eq u v).
Proof.
  unfold branch;set (m:=local_count (clause step)) in *.
  pose proof (push m W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push m W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) T (Succ W) Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [x;k;u] 0 (head_exact step) (here _ _)) as Hinput;
    pose proof (argument C (clause step) T (Succ W) Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [x;k;u] 1 (head_exact step) (here _ _)) as Hindex;
    pose proof (argument C (clause step) T (Succ W) Lookup [binary GExtend (Var 0) (Var 1);index step;output step]
      [x;k;u] 2 (head_exact step) (here _ _)) as Houtput;
    pose proof (shift_premise C step T (Succ W) (invoke Lookup [x;k;u]) (here _ _)) as Hshift;
    assert (Hother:derives C (fact (up m T) (Succ (up m W)) Lookup
      [binary GExtend (Var 0) (Var 1);index step;up m v]))
      by (eapply three_equal;[apply symmetry;exact Hinput|apply symmetry;exact Hindex|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up m v) (output step)))
  end.
  { destruct step.
    - eapply successor_value;[apply under;exact Hmodel| | |exact Hshift|exact Hother].
      + eapply prior_value;[apply under;exact Hprior|].
        eapply right_equality;[exact Hinput|apply first_bound].
      + match goal with |-derives ?C _=>exact (lookup_premise C T (Succ W) (invoke Lookup [x;k;u]) (here _ _)) end.
    - eapply zero_value;[apply under;exact Hmodel|exact Hshift|exact Hother].
  }
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
Definition point_step G W T x k u v (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HF:derives G (fact T (Succ W) Lookup [x;k;u]))
  (HK:derives G (fact T (Succ W) Lookup [x;k;v])) : derives G (Eq u v).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [lookup_zero;lookup_successor] G W T (Succ W) (invoke Lookup [x;k;u]) (Eq u v)).
  split;[exact (point_case G false W T x k u v HL HP HK)|].
  split;[exact (point_case G true W T x k u v HL HP HK)|exact tt].
Defined.
Definition at_step G W T x (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x)) : derives G (at_code W T (Succ W) x).
Proof.
  pose proof (push 3 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold at_code,unique;rewrite !three.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G W T (HL:derives G (model W T (Succ W))) :
  derives G (All (property W T (Succ W))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HL) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;apply at_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T (Succ W))) end.
  apply here.
Defined.
Definition lookup_unique G W T x k u v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Lookup [x;k;u]))
  (HK:derives G (fact T (Succ W) Lookup [x;k;v])) : derives G (Eq u v).
Proof.
  pose proof (all_elim G _ x (all_unique G W T HL)) as HU;rewrite property_inst in HU.
  eapply at_unique;[exact HU|exact HF|exact HK].
Defined.
End ArithmeticLookupFunctionality.
Print Assumptions ArithmeticLookupFunctionality.all_unique.
Print Assumptions ArithmeticLookupFunctionality.lookup_unique.
