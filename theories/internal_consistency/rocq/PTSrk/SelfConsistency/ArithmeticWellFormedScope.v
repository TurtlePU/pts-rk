(** Original Context scope for every auxiliary Wf fact. The context-code
    induction is discharged, using internal scope of typed declarations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticScopeCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWellFormedScopeSyntax ArithmeticWellFormedScopeSteps.
Module ArithmeticWellFormedScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticWellFormedScopeSyntax.ArithmeticWellFormedScopeSyntax ArithmeticWellFormedScopeSteps.ArithmeticWellFormedScopeSteps.
Definition point_step G V B W R T U n D
  (HC:derives G (Le B W)) (HS:derives G (Le (scope_limit V) W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) D)) (HF:derives G (fact T (Succ V) Wf [n;D]))
  (HB:derives G (Le (invoke Context [n;D]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D]).
Proof.
  eapply cases;[|exact HT|exact HF].
  split;[exact (empty_step G V B W R T U n D HU HB)|].
  split;[exact (extension_step G V B W R T U n D HC HS HR HU HT HP HB)|exact tt].
Defined.
Definition at_step G V B W R T U D
  (HC:derives G (Le B W)) (HS:derives G (Le (scope_limit V) W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) D)) : derives G (at_code V W T U D).
Proof.
  pose proof (push 1 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push 1 V G _ HS) as Hscopebound;unfold raise in Hscopebound;cbn [rename_formula] in Hscopebound;rewrite scope_limit_rename in Hscopebound.
  pose proof (push 1 V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 1 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push 1 V G _ HT) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 1 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax Hcapacity|relax Hscopebound|relax Hsource|relax Htarget|relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_scoped G V B W R T U
  (HC:derives G (Le B W)) (HS:derives G (Le (scope_limit V) W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) : derives G (All (property V W T U)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (renaming _ _ S HS) as Hscopebound;cbn [rename_formula] in Hscopebound;rewrite scope_limit_rename in Hscopebound.
  pose proof (renaming _ _ S HR) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HU) as Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (renaming _ _ S HT) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  eapply at_step;[apply under;exact Hcapacity|apply under;exact Hscopebound|apply under;exact Hsource|
    apply under;exact Htarget|apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W T U)) end.
  apply here.
Defined.
Definition context_scope G V B W R T U n D
  (HC:derives G (Le B W)) (HS:derives G (Le (scope_limit V) W))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) Wf [n;D]))
  (HB:derives G (Le (invoke Context [n;D]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Context [n;D]).
Proof. pose proof (all_elim G _ D (all_scoped G V B W R T U HC HS HR HU HT)) as H;rewrite property_inst in H;
  exact (use_at G V W T U D n H HF HB). Defined.
End ArithmeticWellFormedScope.
Print Assumptions ArithmeticWellFormedScope.all_scoped.
Print Assumptions ArithmeticWellFormedScope.context_scope.
