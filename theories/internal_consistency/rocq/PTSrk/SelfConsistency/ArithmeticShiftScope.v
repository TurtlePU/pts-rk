(** Original Shift preserves Scope inside EA. Term-code induction is fully
    discharged, for all cutoffs. The new scope head's carrier bound stays explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticBinaryConstructors
  ArithmeticShiftScopeSyntax ArithmeticShiftScopeLeaves ArithmeticShiftScopeNodes.
Module ArithmeticShiftScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftScopeSyntax.ArithmeticShiftScopeSyntax
  ArithmeticShiftScopeLeaves.ArithmeticShiftScopeLeaves ArithmeticShiftScopeNodes.ArithmeticShiftScopeNodes.
Lemma thrice t : shift_term (shift_term (shift_term t))=up 3 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_step G W T n k t u (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) (HS:derives G (fact T (Succ W) Scope [n;t]))
  (HF:derives G (fact T (Succ W) Shift [k;t;u])) (HB:derives G (Le (invoke Scope [Succ n;u]) W)) :
  derives G (fact T (Succ W) Scope [Succ n;u]).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
    G W T (Succ W) (invoke Shift [k;t;u]) (fact T (Succ W) Scope [Succ n;u])).
  split;[exact (copy_step G shift_sort W T n k t u [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl HL HS HB)|].
  split;[exact (copy_step G shift_below W T n k t u [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl HL HS HB)|].
  split;[exact (above_step G W T n k t u HL HS HB)|].
  split;[exact (node_step G PiNode W T n k t u HL HP HS HB)|].
  split;[exact (node_step G LamNode W T n k t u HL HP HS HB)|].
  split;[exact (node_step G AppNode W T n k t u HL HP HS HB)|exact tt].
Defined.
Definition at_step G W T t (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) : derives G (at_code W T t).
Proof.
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold at_code;rewrite !thrice.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax HM|relax Hprior|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_preserved G W T (HL:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  apply all_intro,imp_intro;apply at_step;[apply under;exact HM|].
  match goal with |-derives ?C _ =>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
  apply here.
Defined.
Definition scope_shift G W T n k t u (HL:derives G (model W T (Succ W)))
  (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) : derives G (fact T (Succ W) Scope [Succ n;u]).
Proof. pose proof (all_elim G _ t (all_preserved G W T HL)) as H;rewrite property_inst in H;
  exact (use_at G W T t n k u H HS HF HB). Defined.
End ArithmeticShiftScope.
Print Assumptions ArithmeticShiftScope.all_preserved.
Print Assumptions ArithmeticShiftScope.scope_shift.
