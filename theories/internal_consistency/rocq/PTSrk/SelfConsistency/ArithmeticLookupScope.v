(** Lookup scope preservation inside EA, with induction on the original
    context code fully discharged and all enclosing shifts retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases ArithmeticLookupCases
  ArithmeticScopeCarrier ArithmeticLookupScopeSyntax ArithmeticLookupScopeSteps.
Module ArithmeticLookupScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticLookupCases.ArithmeticLookupCases ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticLookupScopeSyntax.ArithmeticLookupScopeSyntax ArithmeticLookupScopeSteps.ArithmeticLookupScopeSteps.
Lemma thrice t : shift_term (shift_term (shift_term t))=up 3 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_step G B W R T n g i t (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) g)) (HG:derives G (fact R (Succ B) Context [n;g]))
  (HF:derives G (fact R (Succ B) Lookup [g;i;t])) : derives G (fact T (Succ W) Scope [n;t]).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [clause false;clause true] G B R (Succ B) (invoke Lookup [g;i;t]) (fact T (Succ W) Scope [n;t])).
  split;[exact (clause_step G false B W R T n g i t HC HL HM HP HG)|].
  split;[exact (clause_step G true B W R T n g i t HC HL HM HP HG)|exact tt].
Defined.
Definition at_step G B W R T g (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HP:derives G (before (property B W R T) g)) : derives G (at_code B W R T g).
Proof.
  pose proof (push 3 B G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity.
  pose proof (push 3 B G _ HL) as Hsmall;unfold raise in Hsmall;rewrite model_rename in Hsmall.
  pose proof (push 3 B G _ HM) as Hlarge;unfold raise in Hlarge;rewrite model_rename in Hlarge.
  pose proof (push 3 B G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold at_code;rewrite !thrice.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hcapacity|relax Hsmall|relax Hlarge|relax Hprior|apply under,here|apply here].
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
Definition scope_lookup G B W R T n g i t (HC:derives G (Le (scope_limit B) W))
  (HL:derives G (model B R (Succ B))) (HM:derives G (model W T (Succ W)))
  (HG:derives G (fact R (Succ B) Context [n;g])) (HF:derives G (fact R (Succ B) Lookup [g;i;t])) :
  derives G (fact T (Succ W) Scope [n;t]).
Proof. pose proof (all_elim G _ g (all_preserved G B W R T HC HL HM)) as H;rewrite property_inst in H;
  exact (use_at G B W R T g n i t H HG HF). Defined.
End ArithmeticLookupScope.
Print Assumptions ArithmeticLookupScope.all_preserved.
Print Assumptions ArithmeticLookupScope.scope_lookup.
