(** Complete bounded context-length induction: every accepted identity
    environment has the literal finite Normal entry invariant. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedFacts ArithmeticEnvironmentInvariantProgram
  ArithmeticNormalEnvironmentBounds ArithmeticNormalIdentitySyntax ArithmeticNormalIdentitySteps.
Module ArithmeticNormalIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticNormalEnvironmentBounds.ArithmeticNormalEnvironmentBounds ArithmeticNormalIdentitySyntax.ArithmeticNormalIdentitySyntax ArithmeticNormalIdentitySteps.ArithmeticNormalIdentitySteps.
Definition point_step G B V W L R N A T n F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (HP:derives G (before (property W L A T) n))
  (HS:derives G (fact T (Succ W) (slot Identity) [n;F])) : derives G (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot Identity) [n;F] 0 HS)) as BN.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot Identity) [n;F] 1 HS)) as BF.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G B V W L R N A T n F MA HB BN BF)|].
  split;[exact (node_step G B V W L R N A T n F MR MN MA MT HB BF HP)|exact tt].
Defined.
Definition at_step G B V W L R N A T n
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (HP:derives G (before (property W L A T) n)) : derives G (at_code W L A T n).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ HB) as PB;unfold raise in PB;rewrite cover_rename in PB.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PN|relax PA|relax PT|relax PB|relax PP|apply here].
Defined.
Definition all_normal G B V W L R N A T
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) : derives G (All (property W L A T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HB) as PB;rewrite cover_rename in PB.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT|apply under;exact PB|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T)) end.
  apply here.
Defined.
Definition identity_normal G B V W L R N A T n F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (HS:derives G (fact T (Succ W) (slot Identity) [n;F])) :
  derives G (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (all_elim G _ n (all_normal G B V W L R N A T MR MN MA MT HB)) as H;rewrite property_inst in H.
  exact (use_at G W L A T n F H HS).
Defined.
End ArithmeticNormalIdentity.
Print Assumptions ArithmeticNormalIdentity.all_normal.
Print Assumptions ArithmeticNormalIdentity.identity_normal.
