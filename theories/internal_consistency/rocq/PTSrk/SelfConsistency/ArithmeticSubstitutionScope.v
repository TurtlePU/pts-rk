(** Actual EA scope preservation for ORIGINAL Substitute, with all recursive
    premises discharged. A polynomially larger literal carrier covers discarded
    binder replacements as well as the retained result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticStrongInduction ArithmeticCallBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticScopeCarrier ArithmeticSubstitutionScopeSyntax
  ArithmeticSubstitutionScopeLeaves ArithmeticSubstitutionScopeAbove ArithmeticSubstitutionScopeNodes.
Module ArithmeticSubstitutionScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticSubstitutionScopeSyntax.ArithmeticSubstitutionScopeSyntax
  ArithmeticSubstitutionScopeLeaves.ArithmeticSubstitutionScopeLeaves ArithmeticSubstitutionScopeAbove.ArithmeticSubstitutionScopeAbove
  ArithmeticSubstitutionScopeNodes.ArithmeticSubstitutionScopeNodes.
Lemma four_times t : shift_term (shift_term (shift_term (shift_term t)))=up 4 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_step G B W R T n k v t u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) t)) (HK:derives G (Le k n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;t])) (HV:derives G (fact T (Succ W) Scope [n;v]))
  (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) : derives G (fact T (Succ W) Scope [n;u]).
Proof.
  assert (HB:derives G (Le (invoke Scope [n;u]) W)).
  { eapply head_bound;[exact HC| |].
    - apply forget_successor,reflects;exact (field_bound G R (Succ B) Scope [Succ n;t] 0 HS).
    - apply reflects;exact (field_bound G R (Succ B) Substitute [k;v;t;u] 3 HF). }
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [unmodified false;unmodified true;subst_selected;subst_above;clause PiNode;clause LamNode;clause AppNode]
    G B R (Succ B) (invoke Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u])).
  split;[exact (unmodified_step G false B W R T n k v t u HC HL HM HK HB)|].
  split;[exact (unmodified_step G true B W R T n k v t u HC HL HM HK HB)|].
  split;[exact (selected_step G B W R T n k v t u HV)|].
  split;[exact (above_step G B W R T n k v t u HC HL HM HS HB)|].
  split;[exact (node_step G PiNode B W R T n k v t u HC HL HM HP HK HS HV HB)|].
  split;[exact (node_step G LamNode B W R T n k v t u HC HL HM HP HK HS HV HB)|].
  split;[exact (node_step G AppNode B W R T n k v t u HC HL HM HP HK HS HV HB)|exact tt].
Defined.
Definition at_step G B W R T t (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) t)) : derives G (at_code B W R T t).
Proof.
  pose proof (push 4 B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push 4 B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push 4 B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push 4 B G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold at_code,at_length,at_cutoff,at_replacement,point;rewrite !four_times.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,
    imp_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hcapacity|relax Hsmall|relax Hlarge|relax Hprior|
    apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_preserved G B W R T (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W))) : derives G (All (property B W R T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (renaming _ _ S HL) as Hsmall;rewrite model_rename in Hsmall;cbn [rename_term] in Hsmall.
  pose proof (renaming _ _ S HM) as Hlarge;rewrite model_rename in Hlarge;cbn [rename_term] in Hlarge.
  apply all_intro,imp_intro;apply at_step;[apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge|].
  match goal with |-derives ?C _ =>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B W R T)) end.
  apply here.
Defined.
Definition scope_substitute G B W R T n k v t u (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HV:derives G (fact T (Succ W) Scope [n;v])) (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) :
  derives G (fact T (Succ W) Scope [n;u]).
Proof. pose proof (all_elim G _ t (all_preserved G B W R T HC HL HM)) as H;rewrite property_inst in H;
  exact (use_at G B W R T t n k v u H HK HS HV HF). Defined.
End ArithmeticSubstitutionScope.
Print Assumptions ArithmeticSubstitutionScope.all_preserved.
Print Assumptions ArithmeticSubstitutionScope.scope_substitute.
