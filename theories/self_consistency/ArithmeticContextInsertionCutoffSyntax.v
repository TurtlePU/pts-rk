(** A bounded property for cutoff validity, with induction on the original
    context code. No context-shape or cutoff premise is added to insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.
From PTSrk.SelfConsistency Require Import ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticDiscreteOrder ArithmeticContextInsertionSyntax.
Module ArithmeticContextInsertionCutoffSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds.
Import ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticContextInsertionSyntax.ArithmeticContextInsertionSyntax.
Definition point I r D n k E:=Imp (insertion I r n D k E) (Le k n).
Definition at_code V I r D:=alls 3 V (point (up 3 I) (up 3 r) (up 3 D) (Var 2) (Var 1) (Var 0)).
Definition property V I r:=at_code (shift_term V) (shift_term I) (shift_term r) (Var 0).
Lemma point_bounded I r D n k E : bounded (point I r D n k E).
Proof. apply bounded_imp;[apply insertion_bounded|constructor]. Qed.
Lemma at_bounded V I r D : bounded (at_code V I r D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename I r D n k E f : rename_formula f (point I r D n k E)=point (rename_term f I) (rename_term f r) (rename_term f D) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite insertion_rename;reflexivity. Qed.
Lemma at_rename V I r D f : rename_formula f (at_code V I r D)=at_code (rename_term f V) (rename_term f I) (rename_term f r) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst I r D n k E f : subst_formula f (point I r D n k E)=point (subst_term f I) (subst_term f r) (subst_term f D) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite insertion_subst;reflexivity. Qed.
Lemma at_subst V I r D f : subst_formula f (at_code V I r D)=at_code (subst_term f V) (subst_term f I) (subst_term f r) (subst_term f D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V I r D : inst D (property V I r)=at_code V I r D.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V I r f : rename_formula (lift_rename f) (property V I r)=property (rename_term f V) (rename_term f I) (rename_term f r).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V I r : past (property V I r)=before (property (shift_term V) (shift_term I) (shift_term r)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V I D n k E (H:derives G (at_code V I (Succ V) D))
  (HF:derives G (insertion I (Succ V) n D k E)) : derives G (Le k n).
Proof.
  pose (f:=fun j=>match j with 0=>E|1=>k|_=>n end).
  assert (HB:forall j,j<3->derives G (Le (f j) V)).
  { intros [|[|[|j]]] Hj;try lia;unfold f;apply reflects;
      exact (ltac:(first [exact (field_bound G I (Succ V) Context [n;D;k;E] 3 HF)|
        exact (field_bound G I (Succ V) Context [n;D;k;E] 2 HF)|
        exact (field_bound G I (Succ V) Context [n;D;k;E] 0 HF)])). }
  pose proof (assigned 3 G V _ f HB H) as HH;rewrite point_subst,!assign_up in HH.
  exact (imp_elim _ _ _ HH HF).
Defined.
Definition prior G V I D d n k E (HP:derives G (before (property V I (Succ V)) D))
  (HD:derives G (Le (Succ d) D)) (HF:derives G (insertion I (Succ V) n d k E)) : derives G (Le k n).
Proof.
  pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact (use_at G V I d n k E H HF).
Defined.
End ArithmeticContextInsertionCutoffSyntax.
Print Assumptions ArithmeticContextInsertionCutoffSyntax.prior.
