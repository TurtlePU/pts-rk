(** Removing an actual weak head step preserves readback in the SAME model
    and strictly decreases its literal certificate. No new success is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticWeakFunctionality ArithmeticReadbackExpansionClashes.
Module ArithmeticReadbackHeadForward.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition result V T n s d v:=BEx d (And (Le (Succ (Var 0)) (shift_term d))
 (fact (shift_term T) (Succ (shift_term V)) ReadN [shift_term n;shift_term s;Var 0;shift_term v])).
Lemma result_bounded V T n s d v : bounded (result V T n s d v).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma result_rename V T n s d v f : rename_formula f (result V T n s d v)=
 result (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f s) (rename_term f d) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite fact_rename;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma result_subst V T n s d v f : subst_formula f (result V T n s d v)=
 result (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f s) (subst_term f d) (subst_term f v).
Proof. unfold result,BEx,ArithmeticNormalizedFacts.fact;cbn [subst_formula subst_term];rewrite ArithmeticCheckerFacts.fact_subst;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G V T n s d v e (HE:derives G (Le (Succ e) d))
 (HR:derives G (fact T (Succ V) ReadN [n;s;e;v])) : derives G (result V T n s d v).
Proof.
 apply (ex_intro _ _ e);unfold ArithmeticNormalizedFacts.fact;cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticCheckerFacts.fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply forget_successor;exact HE|apply and_intro;assumption].
Defined.
Definition expansion G V W R T n t w s d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (model V R (Succ W) T (Succ V)))
 (HW:derives G (fact T (Succ V) WeakTarget [n;t;w;s])) :
 branch read_expand G V R (Succ W) T (Succ V) (query ReadN [n;t;d;v]) (result V T n s d v).
Proof.
 pose proof (push 6 V G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 6 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 6 V G _ HW) as PW;unfold raise in PW;rewrite fact_rename in PW;cbn [map] in PW.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;v] 0 eq_refl (here _ _)) as Hscope;
 pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;v] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;v] 2 eq_refl (here _ _)) as HD;
 pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;v] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [n;t;d;v])
 0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WS;
 pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [n;t;d;v])
 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as RS;
 assert (ES:derives C (Eq (Var 5) (up 6 s)))
 end.
 { eapply ArithmeticWeakFunctionality.weak_unique;[apply under;exact PR|apply under;exact PT| |apply under;exact PW].
   eapply transport;[|exact WS].
   split;[exact Hscope|split;[exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply introduce.
 - eapply right_equality;[exact HD|apply second_bound].
 - eapply transport;[|exact RS].
   split;[exact Hscope|split;[exact ES|split;[apply eq_reflexivity|split;[exact HO|exact tt]]]].
Defined.
Definition forward G V W R T n t w s d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (model V R (Succ W) T (Succ V)))
 (HW:derives G (fact T (Succ V) WeakTarget [n;t;w;s]))
 (HR:derives G (fact T (Succ V) ReadN [n;t;d;v])) : derives G (result V T n s d v).
Proof.
 eapply cases;[|exact MT|exact HR].
 split;[exact (ArithmeticReadbackExpansionClashes.atomic_impossible G V R (Succ W) T n t w s d v _ MT HW)|].
 split;[exact (ArithmeticReadbackExpansionClashes.lambda_impossible G V R (Succ W) T n t w s d v _ MT HW)|].
 split;[exact (expansion G V W R T n t w s d v MR MT HW)|exact tt].
Defined.
End ArithmeticReadbackHeadForward.
Print Assumptions ArithmeticReadbackHeadForward.forward.
