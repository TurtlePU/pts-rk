(** Shifting an entire worker environment preserves its sort payload cap.
    The shared list graph stores an individual literal-support witness for
    every environment entry. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticNormalizedFacts ArithmeticNormalShift ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticEnvironmentInvariantViews ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortShift ArithmeticShiftNodesSyntax ArithmeticStrongInduction ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticCallSyntax.
Module ArithmeticWorkerBodySortEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition bounds (B:term) V W L n:=And (Le (invoke Context [n;W]) V) (Le (invoke Context [n;W]) L).
Lemma bounds_rename B V W L n f : rename_formula f (bounds B V W L n)=
 bounds (rename_term f B) (rename_term f V) (rename_term f W) (rename_term f L) (rename_term f n).
Proof. unfold bounds;cbn [rename_formula];rewrite !invoke_rename;reflexivity. Qed.
Definition point W L A T n E F:=Imp (fact A (Succ L) Context [n;E])
  (Imp (fact T (Succ W) Natural [E;F]) (fact A (Succ L) Context [n;F])).
Definition at_code W L A T n E:=BAll W
  (point (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (shift_term E) (Var 0)).
Definition property W L A T n:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded W L A T n E F : bounded (point W L A T n E F).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded W L A T n E : bounded (at_code W L A T n E).
Proof. apply bounded_all,point_bounded. Qed.
Lemma point_rename W L A T n E F f : rename_formula f (point W L A T n E F)=
  point (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W L A T n E F s : subst_formula s (point W L A T n E F)=
  point (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename W L A T n E f : rename_formula f (at_code W L A T n E)=
  at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n) (rename_term f E).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst W L A T n E s : subst_formula s (at_code W L A T n E)=
  at_code (subst_term s W) (subst_term s L) (subst_term s A) (subst_term s T) (subst_term s n) (subst_term s E).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst W L A T n E : inst E (property W L A T n)=at_code W L A T n E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W L A T n f : rename_formula (lift_rename f) (property W L A T n)=
  property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T n : past (property W L A T n)=
  before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W L A T n E F (HU:derives G (at_code W L A T n E))
  (HS:derives G (fact A (Succ L) Context [n;E]))
  (HF:derives G (fact T (Succ W) Natural [E;F])) : derives G (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (all_elim G _ F HU) as H;cbn [inst subst_formula subst_term replace_zero] in H.
  rewrite point_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact H|]|exact HS]|exact HF].
  exact (reflects G _ _ (field_bound G T (Succ W) Natural [E;F] 1 HF)).
Defined.
Definition prior_value G W L A T n E a (HP:derives G (before (property W L A T n) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W L A T n a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition entry_shift G B V W L R N n u v
  (MR:derives G (model B R (Succ B)))
  (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (HB:derives G (bounds B V W L n)) (HV:derives G (Le v W))
  (HN:derives G (fact N (Succ V) Context [n;u]))
  (HS:derives G (fact R (Succ B) Shift [Zero;u;v])) : derives G (fact N (Succ V) Context [n;v]).
Proof. eapply ArithmeticWorkerBodySortShift.preserve;[exact MR|exact MN|exact HN|exact HS|].
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact HV]|eapply and_left;exact HB].
Defined.
Definition empty_step G B V W L R N A T n E F
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (HB:derives G (bounds B V W L n)) (BF:derives G (Le F W)) :
  branch shift_empty G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [n;F]).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_empty R (Succ B) T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF;
    assert (HE:derives C (Le (atom GEmpty) W)) end.
  { cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
    eapply left_equality;[apply symmetry;exact HF|apply under;exact BF]. }
  cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
  match goal with |-derives ?C _=>assert (HN:derives C (ArithmeticEnvironmentInvariantProgram.fact A (Succ L) n (atom GEmpty))) end.
  { eapply ArithmeticEnvironmentInvariantConstructors.empty;[apply under;exact MA|].
    eapply transitive;[apply call_mono;exact HE|eapply and_right;apply under;exact HB]. }
  eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition node_step G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B)))
  (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (HB:derives G (bounds B V W L n)) (BF:derives G (Le F W))
  (HP:derives G (before (property W L A T n) E)) (HN:derives G (fact A (Succ L) Context [n;E])) :
  branch shift_extension G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 4 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
  pose proof (push 4 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 4 W G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
  pose proof (push 4 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ HN) as PH;unfold raise in PH;rewrite fact_rename in PH;cbn [map] in PH.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (external_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HI:derives C (ArithmeticEnvironmentInvariantProgram.fact (up 4 A) (Succ (up 4 L)) (up 4 n)
      (binary GExtend (Var 0) (Var 1)))) by
      (eapply transport;[|apply under;exact PH];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]);
    pose proof (ArithmeticEnvironmentInvariantViews.extension_view C Context (up 4 L) (up 4 N) (Succ (up 4 V))
      (up 4 A) (Succ (up 4 L)) (up 4 n) (Var 0) (Var 1) (under _ _ _ PA) HI) as HV;
    assert (HFN:derives C (ArithmeticEnvironmentInvariantProgram.fact (up 4 A) (Succ (up 4 L))
      (up 4 n) (binary GExtend (Var 2) (Var 3)))) end.
  { eapply ArithmeticEnvironmentInvariantConstructors.extension;[apply under;exact PA| | |].
    - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|
        eapply and_left;exact HV|exact HX].
    - eapply entry_shift;[apply under;exact PR|apply under;exact PN|apply under;exact PB|
        apply under;exact (variable_bound 4 W G 3 ltac:(lia))|eapply and_right;exact HV|exact HS].
    - eapply transitive;[apply call_mono|eapply and_right;apply under;exact PB].
      eapply left_equality;[apply symmetry;exact HF|apply under;exact PF]. }
  eapply transport;[|exact HFN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition point_step G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HP:derives G (before (property W L A T n) E))
  (HN:derives G (fact A (Succ L) Context [n;E])) (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) :
  derives G (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HS)) as BF.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G B V W L R N A T n E F MA HB BF)|].
  split;[exact (node_step G B V W L R N A T n E F MR MN MA HB BF HP HN)|exact tt].
Defined.
Definition at_step G B V W L R N A T n E
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HP:derives G (before (property W L A T n) E)) :
  derives G (at_code W L A T n E).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PN|relax PA|relax PT|relax PB|relax PP|apply under,here|apply here].
Defined.
Definition all_preserved G B V W L R N A T n
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) : derives G (All (property W L A T n)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticWorkerBodySortSupport.model_rename in PN.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HB) as PB;rewrite bounds_rename in PB.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT|apply under;exact PB|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T n)) end.
  apply here.
Defined.
Definition shift_entries G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticWorkerBodySortSupport.model V N))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Context L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (bounds B V W L n)) (HN:derives G (fact A (Succ L) Context [n;E]))
  (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) : derives G (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (all_elim G _ E (all_preserved G B V W L R N A T n MR MN MA MT HB)) as H;rewrite property_inst in H.
  exact (use_at G W L A T n E F H HN HS).
Defined.
End ArithmeticWorkerBodySortEnvironment.
Print Assumptions ArithmeticWorkerBodySortEnvironment.shift_entries.
