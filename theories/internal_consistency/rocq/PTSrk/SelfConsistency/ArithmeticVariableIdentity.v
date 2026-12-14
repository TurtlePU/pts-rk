(** Complete bounded context-length induction: every accepted identity
    environment has the literal consecutive-variable invariant at zero. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticNumericConstructors
  ArithmeticVariableEnvironmentBounds ArithmeticVariableIdentitySyntax ArithmeticVariableIdentitySteps.
Module ArithmeticVariableIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds ArithmeticVariableIdentitySyntax.ArithmeticVariableIdentitySyntax ArithmeticVariableIdentitySteps.ArithmeticVariableIdentitySteps.
Definition point_step G B W L R A T n F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HZ:derives G (fact R (Succ B) Natural [Zero;Zero]))
  (HB:derives G (cover B W L)) (HP:derives G (before (property W L A T) n))
  (HS:derives G (fact T (Succ W) (slot Identity) [n;F])) : derives G (fact A (Succ L) Context [Zero;F]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot Identity) [n;F] 1 HS)) as BF.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G B W L R A T n F MA HB BF)|].
  split;[exact (node_step G B W L R A T n F MR MA MT HB HZ BF HP)|exact tt].
Defined.
Definition at_step G B W L R A T n
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HZ:derives G (fact R (Succ B) Natural [Zero;Zero]))
  (HB:derives G (cover B W L)) (HP:derives G (before (property W L A T) n)) : derives G (at_code W L A T n).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ HZ) as PZ;unfold raise in PZ;rewrite fact_rename in PZ;cbn [map rename_term] in PZ.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ HB) as PB;unfold raise in PB;rewrite cover_rename in PB.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PA|relax PT|relax PZ|relax PB|relax PP|apply here].
Defined.
Definition all_variables G B W L R A T
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HZ:derives G (fact R (Succ B) Natural [Zero;Zero]))
  (HB:derives G (cover B W L)) : derives G (All (property W L A T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S HZ) as PZ;rewrite fact_rename in PZ;cbn [map rename_term] in PZ.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HB) as PB;rewrite cover_rename in PB.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PA|apply under;exact PT|apply under;exact PZ|apply under;exact PB|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T)) end.
  apply here.
Defined.
Definition identity_variables G B W L R A T n F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HZ:derives G (fact R (Succ B) Natural [Zero;Zero]))
  (HB:derives G (cover B W L)) (HS:derives G (fact T (Succ W) (slot Identity) [n;F])) :
  derives G (fact A (Succ L) Context [Zero;F]).
Proof.
  pose proof (all_elim G _ n (all_variables G B W L R A T MR MA MT HZ HB)) as H;rewrite property_inst in H.
  exact (use_at G W L A T n F H HS).
Defined.
Definition from_bounds G B W L R A T n E
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (HZ:derives G (Le (invoke Natural [Zero;Zero]) B))
  (HI:derives G (fact T (Succ W) (slot Identity) [n;E])) : derives G (fact A (Succ L) Context [Zero;E]).
Proof. eapply identity_variables;[exact MR|exact MA|exact MT|eapply ArithmeticNumericConstructors.zero;[exact MR|exact HZ]|exact HC|exact HI]. Defined.
End ArithmeticVariableIdentity.
Print Assumptions ArithmeticVariableIdentity.all_variables.
Print Assumptions ArithmeticVariableIdentity.identity_variables.
Print Assumptions ArithmeticVariableIdentity.from_bounds.
