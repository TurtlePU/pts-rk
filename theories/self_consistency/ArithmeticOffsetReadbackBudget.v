(** One destination and certificate bound for all calls in a fixed offset
    setup. The depth and hidden output do not change this bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticOffsetNormalBridge
 ArithmeticFixedStandardReadback ArithmeticStandardReadbackBudget ArithmeticTermTowerBounds ArithmeticOffsetStandardReadback.
Module ArithmeticOffsetReadbackBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Definition reserve P:=Add (base P) (base P).
Definition uniform P:=ArithmeticTermTowerBounds.iterate ArithmeticFixedStandardReadback.fixed_height (reserve P).
Lemma uniform_rename P f : rename_term f (uniform P)=uniform (rename_parameters f P).
Proof. unfold uniform;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma uniform_subst P f : subst_term f (uniform P)=uniform (subst_parameters f P).
Proof. unfold uniform;rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition capacity G P n k e t j u a
 (HF:derives G (source P n t j u)) (HI:derives G (shifted P k e t a)) :
 derives G (Le (ArithmeticFixedStandardReadback.limit (Add n e) a j) (uniform P)).
Proof.
 apply ArithmeticFixedStandardReadback.tower_bound.
 - apply ArithmeticAdditionOrder.monotone;[exact (source_field G P n t j u 0 HF)|exact (shift_field G P k e t a 1 HI)].
 - eapply transitive;[exact (shift_field G P k e t a 3 HI)|apply extend_right].
 - eapply transitive;[exact (source_field G P n t j u 2 HF)|apply extend_right].
Defined.
Definition syntax_capacity G P n e a j
 (HB:derives G (Le (ArithmeticFixedStandardReadback.limit (Add n e) a j) (uniform P))) :
 derives G (Le (ArithmeticFixedStandardReadback.destination_bound (Add n e) a j) (uniform P)).
Proof. eapply transitive;[apply extend_right|exact HB]. Defined.
Definition normal_capacity G P n e a j
 (HB:derives G (Le (ArithmeticFixedStandardReadback.limit (Add n e) a j) (uniform P))) :
 derives G (Le (ArithmeticFixedStandardReadback.normalized_bound (Add n e) a j) (uniform P)).
Proof. eapply transitive;[eapply transitive;[apply extend_right|apply extend_left]|exact HB]. Defined.
Definition certificate_capacity G P n e a j
 (HB:derives G (Le (ArithmeticFixedStandardReadback.limit (Add n e) a j) (uniform P))) :
 derives G (Le (ArithmeticStandardReadbackBudget.normal_bound (Add n e) a j) (uniform P)).
Proof. eapply transitive;[eapply transitive;[apply extend_left|apply extend_left]|exact HB]. Defined.
Definition result P n e a b Z Q:=BEx (uniform P)
 (ArithmeticNormalizedFacts.fact (shift_term Q) (Succ (shift_term Z)) ReadN
 [Add (shift_term n) (shift_term e);shift_term a;Var 0;shift_term b]).
Lemma result_rename P n e a b Z Q f : rename_formula f (result P n e a b Z Q)=
 result (rename_parameters f P) (rename_term f n) (rename_term f e) (rename_term f a)
 (rename_term f b) (rename_term f Z) (rename_term f Q).
Proof. unfold result,BEx;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename;
 cbn [map rename_term lift_rename];rewrite !rename_shift,uniform_rename;reflexivity. Qed.
Definition enlarge_exists G B C A (HB:derives G (Le B C)) (HA:derives G (BEx B A)) : derives G (BEx C A).
Proof.
 pose proof (renaming _ _ S HB) as PB.
 eapply ex_elim;[exact HA|].
 apply fresh_exists,and_intro.
 - eapply transitive;[eapply and_left;apply here|apply under;exact PB].
 - eapply and_right;apply here.
Defined.
Definition widen G P n e a j b W U Z Q
 (HB:derives G (Le (ArithmeticStandardReadbackBudget.normal_bound (Add n e) a j) (uniform P)))
 (HR:derives G (ArithmeticFixedStandardReadback.result (Add n e) a j b W U Z Q)) :
 derives G (result P n e a b Z Q).
Proof. exact (enlarge_exists G _ _ _ HB HR). Defined.
Definition construct G P n k e t j u a b W U Z Q
 (HM:derives G (conditions P)) (HC:derives G (ArithmeticOffsetNormalBridge.capacities P))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) Normal [n;u]))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (uniform P) W)) (CZ:derives G (Le (uniform P) Z)) :
 derives G (result P n e a b Z Q).
Proof.
 pose proof (capacity G P n k e t j u a HF HI) as HB.
 eapply widen;[exact (certificate_capacity G P n e a j HB)|].
 exact (ArithmeticOffsetStandardReadback.construct G P n k e t j u a b W U Z Q HM HC HK HE HS HF HN HI HO MU MQ
  (transitive G _ _ _ (syntax_capacity G P n e a j HB) CW)
  (transitive G _ _ _ (normal_capacity G P n e a j HB) CZ)).
Defined.
End ArithmeticOffsetReadbackBudget.
Print Assumptions ArithmeticOffsetReadbackBudget.capacity.
Print Assumptions ArithmeticOffsetReadbackBudget.construct.
