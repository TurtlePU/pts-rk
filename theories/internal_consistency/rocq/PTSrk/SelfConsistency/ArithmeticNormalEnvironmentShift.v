(** Complete bounded source-list induction discharges normal shift preservation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedFacts ArithmeticEnvironmentInvariantProgram
  ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalEnvironmentShiftSteps.
Module ArithmeticNormalEnvironmentShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticNormalEnvironmentShiftSyntax.ArithmeticNormalEnvironmentShiftSyntax ArithmeticNormalEnvironmentShiftSteps.ArithmeticNormalEnvironmentShiftSteps.
Definition point_step G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HP:derives G (before (property W L A T n) E))
  (HN:derives G (fact A (Succ L) Context [n;E])) (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) :
  derives G (fact A (Succ L) Context [Succ n;F]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HS)) as BF.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G B V W L R N A T n E F MA HB BF)|].
  split;[exact (node_step G B V W L R N A T n E F MR MN MA HB BF HP HN)|exact tt].
Defined.
Definition at_step G B V W L R N A T n E
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HP:derives G (before (property W L A T n) E)) :
  derives G (at_code W L A T n E).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PN|relax PA|relax PT|relax PB|relax PP|apply under,here|apply here].
Defined.
Definition all_preserved G B V W L R N A T n
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) : derives G (All (property W L A T n)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HB) as PB;rewrite bounds_rename in PB.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT|apply under;exact PB|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T n)) end.
  apply here.
Defined.
Definition shift_normal G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HN:derives G (fact A (Succ L) Context [n;E]))
  (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) : derives G (fact A (Succ L) Context [Succ n;F]).
Proof.
  pose proof (all_elim G _ E (all_preserved G B V W L R N A T n MR MN MA MT HB)) as H;rewrite property_inst in H.
  exact (use_at G W L A T n E F H HN HS).
Defined.
End ArithmeticNormalEnvironmentShift.
Print Assumptions ArithmeticNormalEnvironmentShift.all_preserved.
Print Assumptions ArithmeticNormalEnvironmentShift.shift_normal.
