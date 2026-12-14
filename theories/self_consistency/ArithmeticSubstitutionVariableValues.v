(** Actual EA values of the three variable-substitution cases. Numeric
    functionality and encoding injectivity separate the original clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticCallCongruence ArithmeticCheckerProgram
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticNaturalInjectivity ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards.
Module ArithmeticSubstitutionVariableValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticNaturalInjectivity.ArithmeticNaturalInjectivity
  ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards.ArithmeticSubstitutionVariableGuards.
Definition below_value G W T k v a i u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (Le (Succ i) k))
  (HF:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;u])) : derives G (Eq u (unary TVar a)).
Proof.
  eapply run;[|exact (substitution_invert G TVar W T (Succ W) k v a u HL HF)].
  change (branches [subst_below;subst_selected;subst_above] G W T (Succ W)
    (invoke Substitute [k;v;unary TVar a;u]) (Eq u (unary TVar a))).
  split;[exact (copy_branch subst_below G W T (Succ W) Substitute
    [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [k;v;unary TVar a;u] 3 2 eq_refl eq_refl)|].
  split;[exact (reject G Below Selected W T k v a i u _ ltac:(discriminate) HL HN HB)|].
  split;[exact (reject G Below Above W T k v a i u _ ltac:(discriminate) HL HN HB)|exact tt].
Defined.
Definition selected_value G W T k v a u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;k]))
  (HF:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;u])) : derives G (Eq u v).
Proof.
  eapply run;[|exact (substitution_invert G TVar W T (Succ W) k v a u HL HF)].
  change (branches [subst_below;subst_selected;subst_above] G W T (Succ W)
    (invoke Substitute [k;v;unary TVar a;u]) (Eq u v)).
  split;[exact (reject G Selected Below W T k v a k u v ltac:(discriminate) HL HN (eq_reflexivity G k))|].
  split;[exact (copy_branch subst_selected G W T (Succ W) Substitute
    [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;v;unary TVar a;u] 3 1 eq_refl eq_refl)|].
  split;[exact (reject G Selected Above W T k v a k u v ltac:(discriminate) HL HN (eq_reflexivity G k))|exact tt].
Defined.
Definition above_output G W T k v a i b u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;Succ i]))
  (HS:derives G (fact T (Succ W) Natural [b;i])) :
  branch subst_above G W T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) (Eq u (unary TVar b)).
Proof.
  unfold branch.
  change (derives (matrix subst_above T (Succ W) (invoke Substitute [k;v;unary TVar a;u])::context 5 W G)
    (Eq (up 5 u) (up 5 (unary TVar b)))).
  pose proof (push 5 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 W G _ HN) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push 5 W G _ HS) as Hpred;unfold raise in Hpred;rewrite fact_rename in Hpred;cbn [map] in Hpred.
  match goal with |-derives ?C _=>
    assert (HI:derives C (And (Eq (Var 0) (up 5 k))
      (And (Eq (Var 1) (up 5 v)) (Eq (Succ (Var 4)) (Succ (up 5 i))))))
      by (eapply (input_agreement C Above W T k v a (Succ i) u);[apply under;exact Hmodel|apply under;exact Hnum|apply here]);
    pose proof (premise C subst_above T (Succ W) (invoke Substitute [k;v;unary TVar a;u])
      2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as Hchild;
    pose proof (output_equation C Above T (Succ W) k v a u (here _ _)) as Houtput;
    assert (HE:derives C (Eq (Var 4) (up 5 i)))
      by (eapply imp_elim;[apply arithmetic,successor_injective|exact (and_right _ _ _ (and_right _ _ _ HI))]);
    assert (HF:derives C (fact (up 5 T) (Succ (up 5 W)) Natural [Var 3;up 5 i]))
      by (eapply two_equal;[apply eq_reflexivity|exact HE|exact Hchild]);
    assert (Hcode:derives C (Eq (Var 3) (up 5 b)))
      by (eapply natural_injective;[apply under;exact Hmodel|exact HF|apply under;exact Hpred])
  end.
  eapply ArithmeticEquality.transitivity;[apply symmetry;exact Houtput|].
  unfold up;rewrite ArithmeticArgumentPruning.unary_rename.
  unfold unary;apply pair_equal;[apply eq_reflexivity|exact Hcode].
Defined.
Definition above_value G W T k v a i b u (HL:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;Succ i]))
  (HS:derives G (fact T (Succ W) Natural [b;i])) (HB:derives G (Le k i))
  (HF:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;u])) : derives G (Eq u (unary TVar b)).
Proof.
  eapply run;[|exact (substitution_invert G TVar W T (Succ W) k v a u HL HF)].
  change (branches [subst_below;subst_selected;subst_above] G W T (Succ W)
    (invoke Substitute [k;v;unary TVar a;u]) (Eq u (unary TVar b))).
  split;[exact (reject G Above Below W T k v a (Succ i) u _ ltac:(discriminate) HL HN (successor_monotone G k i HB))|].
  split;[exact (reject G Above Selected W T k v a (Succ i) u _ ltac:(discriminate) HL HN (successor_monotone G k i HB))|].
  split;[exact (above_output G W T k v a i b u HL HN HS)|exact tt].
Defined.
End ArithmeticSubstitutionVariableValues.
Print Assumptions ArithmeticSubstitutionVariableValues.below_value.
Print Assumptions ArithmeticSubstitutionVariableValues.selected_value.
Print Assumptions ArithmeticSubstitutionVariableValues.above_value.
