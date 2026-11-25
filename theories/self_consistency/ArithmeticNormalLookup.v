(** Normality of original lookup in normalized well-formed contexts is an
    EA deduction. Context induction and all intervening shifts are discharged;
    target capacities remain explicit literal polynomial bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticNormalLookupSyntax ArithmeticNormalLookupSteps.
Module ArithmeticNormalLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalLookupSyntax.ArithmeticNormalLookupSyntax ArithmeticNormalLookupSteps.ArithmeticNormalLookupSteps.
Definition point_step G V B W Z R S T U n D i u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HP:derives G (before (property V B Z R T U) D)) (HW:derives G (fact T (Succ V) Wf [n;D]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [D;i;u])) :
  derives G (fact U (Succ Z) Normal [n;u]).
Proof.
  assert (HN:derives G (Le n (Add V B))) by
    (eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot Wf) [n;D] 0 HW)|apply extend_right]).
  eapply cases;[|exact HT|exact HW].
  split;[exact (empty_step G V B Z R T U n D i u HR HF)|].
  split;[exact (extension_step G V B W Z R S T U n D i u HC HZ HR HS HT HU HN HP HF)|exact tt].
Defined.
Definition at_step G V B W Z R S T U D
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HP:derives G (before (property V B Z R T U) D)) : derives G (at_code V B Z R T U D).
Proof.
  pose proof (push 3 (Add V B) G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (push 3 (Add V B) G _ HZ) as Hnormalcapacity;unfold raise in Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (push 3 (Add V B) G _ HR) as Hsmall;unfold raise in Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (push 3 (Add V B) G _ HS) as Hlarge;unfold raise in Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (push 3 (Add V B) G _ HT) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push 3 (Add V B) G _ HU) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 (Add V B) G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax Hcapacity|relax Hnormalcapacity|relax Hsmall|relax Hlarge|relax Hsource|relax Hmodel|
    relax Hprior|apply under,here|apply here].
Defined.
Definition all_normal G V B W Z R S T U
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z))) : derives G (All (property V B Z R T U)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite scope_limit_rename in Hcapacity;cbn [rename_term] in Hcapacity.
  pose proof (renaming _ _ Datatypes.S HZ) as Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite both_rename in Hnormalcapacity;cbn [rename_term] in Hnormalcapacity.
  pose proof (renaming _ _ Datatypes.S HR) as Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (renaming _ _ Datatypes.S HS) as Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (renaming _ _ Datatypes.S HT) as Hsource;rewrite model_rename in Hsource.
  pose proof (renaming _ _ Datatypes.S HU) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  eapply at_step;[apply under;exact Hcapacity|apply under;exact Hnormalcapacity|apply under;exact Hsmall|
    apply under;exact Hlarge|apply under;exact Hsource|apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V B Z R T U)) end.
  apply here.
Defined.
Definition lookup_normal G V B W Z R S T U n D i u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HW:derives G (fact T (Succ V) Wf [n;D]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ B) Lookup [D;i;u])) :
  derives G (fact U (Succ Z) Normal [n;u]).
Proof. pose proof (all_elim G _ D (all_normal G V B W Z R S T U HC HZ HR HS HT HU)) as H;rewrite property_inst in H;
  exact (use_at G V B Z R T U D n i u H HW HF). Defined.
End ArithmeticNormalLookup.
Print Assumptions ArithmeticNormalLookup.all_normal.
Print Assumptions ArithmeticNormalLookup.lookup_normal.
