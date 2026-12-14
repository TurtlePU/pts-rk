(** Scope weakening in the ORIGINAL finite checker, with fully discharged
    term-code induction. Only the new root's actual carrier bound is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticBinaryConstructors
  ArithmeticScopeConstructors ArithmeticScopeWeakeningSyntax ArithmeticScopeWeakeningSteps.
Module ArithmeticScopeWeakening.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors
  ArithmeticScopeWeakeningSyntax.ArithmeticScopeWeakeningSyntax ArithmeticScopeWeakeningSteps.ArithmeticScopeWeakeningSteps.
Lemma twice t : shift_term (shift_term t)=up 2 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Definition point_step G W T n m t (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) (HN:derives G (Le n m))
  (HF:derives G (fact T (Succ W) Scope [n;t])) (HB:derives G (Le (invoke Scope [m;t]) W)) :
  derives G (fact T (Succ W) Scope [m;t]).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [leaf_clause false;leaf_clause true;node_clause PiNode;node_clause LamNode;node_clause AppNode]
    G W T (Succ W) (invoke Scope [n;t]) (fact T (Succ W) Scope [m;t])).
  split;[exact (leaf_step G false W T n m t HL HN HB)|].
  split;[exact (leaf_step G true W T n m t HL HN HB)|].
  split;[exact (node_step G PiNode W T n m t HL HP HN HB)|].
  split;[exact (node_step G LamNode W T n m t HL HP HN HB)|].
  split;[exact (node_step G AppNode W T n m t HL HP HN HB)|exact tt].
Defined.
Definition stable_step G W T t (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T) t)) : derives G (stable W T t).
Proof.
  pose proof (push 2 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 2 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold stable;rewrite !twice.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax HM|relax Hprior|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_stable G W T (HL:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
  apply course_of_values;[apply stable_bounded|].
  pose proof (renaming _ _ S HL) as HM;rewrite model_rename in HM;cbn [rename_term] in HM.
  apply all_intro,imp_intro;apply stable_step;[apply under;exact HM|].
  match goal with |-derives ?C _ =>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
  apply here.
Defined.
Definition scope_weaken G W T n m t (HL:derives G (model W T (Succ W)))
  (HN:derives G (Le n m)) (HF:derives G (fact T (Succ W) Scope [n;t]))
  (HB:derives G (Le (invoke Scope [m;t]) W)) : derives G (fact T (Succ W) Scope [m;t]).
Proof. pose proof (all_elim G _ t (all_stable G W T HL)) as H;rewrite property_inst in H;
  exact (use_stable G W T t n m H HN HF HB). Defined.
End ArithmeticScopeWeakening.
Print Assumptions ArithmeticScopeWeakening.all_stable.
Print Assumptions ArithmeticScopeWeakening.scope_weaken.
