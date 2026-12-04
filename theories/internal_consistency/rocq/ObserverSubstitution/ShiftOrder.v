(** Every original Shift weakly increases its actual arithmetized subject code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion
 ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticClauseArguments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticPairSquaring
 ArithmeticStrongInduction ArithmeticDomainDeductions ArithmeticPositiveInjectivity ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticStructuralCallBounds.
From ObserverSubstitution Require Import NumeralOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition result t u:=Le t u.
Lemma result_rename t u f : rename_formula f (result t u)=result (rename_term f t) (rename_term f u).
Proof. reflexivity. Qed.
Lemma result_subst t u f : subst_formula f (result t u)=result (subst_term f t) (subst_term f u).
Proof. reflexivity. Qed.
Definition at_code W T t:=BAll W (BAll (shift_term W)
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Shift
 [Var 1;shift_term (shift_term t);Var 0]) (result (shift_term (shift_term t)) (Var 0)))).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded W T t : bounded (at_code W T t).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma at_rename W T t f : rename_formula f (at_code W T t)=
 at_code (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite fact_rename,result_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst W T t s : subst_formula s (at_code W T t)=
 at_code (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite fact_subst,result_subst,!lift_shift;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=at_code W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=
 property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T t k u (H:derives G (at_code W T t))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (result t u).
Proof.
 assert (HK:derives G (Le k W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 0 HF)).
 assert (HU:derives G (Le u W)) by (apply reflects;exact (field_bound G T (Succ W) Shift [k;t;u] 2 HF)).
 pose proof (all_elim G _ k H) as H1.
 cbn [inst subst_formula subst_term replace_zero] in H1.
 repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
 pose proof (imp_elim _ _ _ H1 HK) as H2.
 pose proof (all_elim G _ u H2) as H3.
 cbn [inst subst_formula subst_term replace_zero] in H3.
 repeat (progress (rewrite ?fact_subst,?result_subst,?lift_shift,?instantiate_shift_term in H3;
 cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
 exact (imp_elim _ _ _ (imp_elim _ _ _ H3 HU) HF).
Defined.
Definition prior G W T t a k u (H:derives G (before (property W T) t))
 (HA:derives G (Le (Succ a) t)) (HF:derives G (fact T (Succ W) Shift [k;a;u])) : derives G (result a u).
Proof. pose proof (use_row G _ t a H HA) as K;rewrite property_inst in K;
 exact (use_at G W T a k u K HF). Defined.
Definition copy_branch G c W T t k u args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E;unfold result;eapply right_equality;[exact E|apply reflexive].
Defined.
Definition above_branch G W T t k u (HM:derives G (model W T (Succ W))) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (result t u))).
 unfold raise;rewrite result_rename;unfold result.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C shift_above T (Succ W) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 cbn [nth] in EI,EO;eapply left_equality;[exact EI|].
 eapply right_equality;[exact EO|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]. eapply NumeralOrder.natural;[apply under;exact PM|exact HA|exact HB].
Defined.
Definition node_branch G W T q t k u (HP:derives G (before (property W T) t)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (result t u).
Proof.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite local_size;unfold raise;rewrite result_rename;unfold result.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply left_equality;[exact EI|].
 eapply right_equality;[exact EO|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - eapply prior;[apply under;exact PP| |exact FA].
   eapply right_equality;[exact EI|apply first_bound].
 - eapply prior;[apply under;exact PP| |exact FB].
   eapply right_equality;[exact EI|apply second_bound].
Defined.
Definition point_step G W T t k u (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (result t u).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Shift [k;t;u]) (result t u)).
 split;[exact (copy_branch G shift_sort W T t k u [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl)|].
 split;[exact (copy_branch G shift_below W T t k u [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl)|].
 split;[exact (above_branch G W T t k u HM)|].
 split;[exact (node_branch G W T PiNode t k u HP)|].
 split;[exact (node_branch G W T LamNode t k u HP)|].
 split;[exact (node_branch G W T AppNode t k u HP)|exact tt].
Defined.
Definition at_step G W T t (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t)) : derives G (at_code W T t).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold at_code;rewrite !ArithmeticPositiveInjectivity.twice.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_bounds G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;apply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G W T t k u (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (Le t u).
Proof.
 pose proof (all_elim G _ t (all_bounds G W T HM)) as H;rewrite property_inst in H.
 exact (use_at G W T t k u H HF).
Defined.
Definition universal : derives []
 (All (All (All (All (All (Imp (model (Var 4) (Var 3) (Succ (Var 4)))
 (Imp (fact (Var 3) (Succ (Var 4)) Shift [Var 2;Var 1;Var 0])
 (Le (Var 1) (Var 0))))))))).
Proof. do 5 apply all_intro;apply imp_intro,imp_intro;eapply bound;[apply under,here|apply here]. Defined.
Print Assumptions universal.
