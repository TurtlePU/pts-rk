(** Original scope of auxiliary normal, atomic and typed subjects. A single
    bounded source-code induction discharges every recursive premise, retaining
    the literal head bound and all original syntax-model guards. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax
  ArithmeticAuxiliaryScopeSyntax ArithmeticTypingScopeSteps ArithmeticNormalScopeSteps.
Module ArithmeticAuxiliaryScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticAuxiliaryScopeSyntax.ArithmeticAuxiliaryScopeSyntax.
Definition point_step G q V B W R T U n D t A
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) t))
  (HF:derives G (fact T (Succ V) (operation q) (arguments q n D t A)))
  (HB:derives G (Le (invoke Scope [n;t]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  destruct q.
  - exact (ArithmeticNormalScopeSteps.normal_step G V B W R T U n t HC HR HU HT HP HF HB).
  - exact (ArithmeticNormalScopeSteps.atomic_step G V B W R T U n t HC HR HU HT HP HF HB).
  - eapply cases;[|exact HT|exact HF].
    split;[exact (ArithmeticTypingScopeSteps.leaf_step G false V B W R T U n D t A HC HR HU HB)|].
    split;[exact (ArithmeticTypingScopeSteps.leaf_step G true V B W R T U n D t A HC HR HU HB)|].
    split;[exact (ArithmeticTypingScopeSteps.node_step G PiNode V B W R T U n D t A HU HP HB)|].
    split;[exact (ArithmeticTypingScopeSteps.node_step G LamNode V B W R T U n D t A HU HP HB)|].
    split;[exact (ArithmeticTypingScopeSteps.node_step G AppNode V B W R T U n D t A HU HP HB)|exact tt].
Defined.
Definition at_step G q V B W R T U t
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) t)) : derives G (at_code q V W T U t).
Proof.
  pose proof (push 3 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (push 3 V G _ HR) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 3 V G _ HU) as Htarget;unfold raise in Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (push 3 V G _ HT) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply (point_step _ q);[relax Hcapacity|relax Hsource|relax Htarget|relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_scoped G V B W R T U
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V))) : derives G (All (property V W T U)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (renaming _ _ S HR) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HU) as Htarget;rewrite ArithmeticCheckerFacts.model_rename in Htarget.
  pose proof (renaming _ _ S HT) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W T U));apply here) end.
  apply and_intro.
  - eapply (at_step _ NormalSubject);[apply under;exact Hcapacity|apply under;exact Hsource|
      apply under;exact Htarget|apply under;exact Hmodel|exact HP].
  - apply and_intro.
    + eapply (at_step _ AtomicSubject);[apply under;exact Hcapacity|apply under;exact Hsource|
        apply under;exact Htarget|apply under;exact Hmodel|exact HP].
    + eapply (at_step _ TypedSubject);[apply under;exact Hcapacity|apply under;exact Hsource|
        apply under;exact Htarget|apply under;exact Hmodel|exact HP].
Defined.
Definition auxiliary_scope G q V B W R T U n D t A
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) (operation q) (arguments q n D t A)))
  (HB:derives G (Le (invoke Scope [n;t]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  pose proof (all_elim G _ t (all_scoped G V B W R T U HC HR HU HT)) as H;rewrite property_inst in H.
  eapply (use_at _ q);[|exact HF|exact HB].
  destruct q;[exact (and_left _ _ _ H)|exact (and_left _ _ _ (and_right _ _ _ H))|exact (and_right _ _ _ (and_right _ _ _ H))].
Defined.
Definition normal_scope G normal V B W R T U n t
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HB:derives G (Le (invoke Scope [n;t]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof.
  eapply (auxiliary_scope _ (shape normal) _ _ _ _ _ _ _ Zero _ Zero);
    [exact HC|exact HR|exact HU|exact HT| |exact HB].
  rewrite shape_operation,shape_arguments;exact HF.
Defined.
Definition typing_scope G V B W R T U n D t A
  (HC:derives G (Le B W)) (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HU:derives G (ArithmeticCheckerFacts.model W U (Succ W))) (HT:derives G (model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A]))
  (HB:derives G (Le (invoke Scope [n;t]) W)) : derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]).
Proof. exact (auxiliary_scope G TypedSubject V B W R T U n D t A HC HR HU HT HF HB). Defined.
End ArithmeticAuxiliaryScope.
Print Assumptions ArithmeticAuxiliaryScope.all_scoped.
Print Assumptions ArithmeticAuxiliaryScope.normal_scope.
Print Assumptions ArithmeticAuxiliaryScope.typing_scope.
