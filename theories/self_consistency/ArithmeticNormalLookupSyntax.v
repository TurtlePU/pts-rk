(** Context-code induction for normality of original Lookup in a normalized
    well-formed context. Quantified fields use the two source carriers only. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram.
Module ArithmeticNormalLookupSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition point V B Z R T U n D i u:=Imp (fact T (Succ V) (slot Wf) [n;D])
  (Imp (fact R (Succ B) Lookup [D;i;u]) (fact U (Succ Z) (slot Normal) [n;u])).
Definition at_code V B Z R T U D:=alls 3 (Add V B)
  (point (up 3 V) (up 3 B) (up 3 Z) (up 3 R) (up 3 T) (up 3 U) (Var 2) (up 3 D) (Var 1) (Var 0)).
Definition property V B Z R T U:=at_code (shift_term V) (shift_term B) (shift_term Z)
  (shift_term R) (shift_term T) (shift_term U) (Var 0).
Lemma point_bounded V B Z R T U n D i u : bounded (point V B Z R T U n D i u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_bounded V B Z R T U D : bounded (at_code V B Z R T U D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V B Z R T U n D i u f : rename_formula f (point V B Z R T U n D i u)=
  point (rename_term f V) (rename_term f B) (rename_term f Z) (rename_term f R) (rename_term f T)
    (rename_term f U) (rename_term f n) (rename_term f D) (rename_term f i) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst V B Z R T U n D i u s : subst_formula s (point V B Z R T U n D i u)=
  point (subst_term s V) (subst_term s B) (subst_term s Z) (subst_term s R) (subst_term s T)
    (subst_term s U) (subst_term s n) (subst_term s D) (subst_term s i) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename V B Z R T U D f : rename_formula f (at_code V B Z R T U D)=
  at_code (rename_term f V) (rename_term f B) (rename_term f Z) (rename_term f R) (rename_term f T)
    (rename_term f U) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V B Z R T U D s : subst_formula s (at_code V B Z R T U D)=
  at_code (subst_term s V) (subst_term s B) (subst_term s Z) (subst_term s R) (subst_term s T)
    (subst_term s U) (subst_term s D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V B Z R T U D : inst D (property V B Z R T U)=at_code V B Z R T U D.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V B Z R T U f : rename_formula (lift_rename f) (property V B Z R T U)=
  property (rename_term f V) (rename_term f B) (rename_term f Z) (rename_term f R) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V B Z R T U : past (property V B Z R T U)=
  before (property (shift_term V) (shift_term B) (shift_term Z) (shift_term R) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V B Z R T U D n i u (HP:derives G (at_code V B Z R T U D))
  (HW:derives G (fact T (Succ V) (slot Wf) [n;D])) (HF:derives G (fact R (Succ B) Lookup [D;i;u])) :
  derives G (fact U (Succ Z) (slot Normal) [n;u]).
Proof.
  pose (a:=fun j=>match j with 0=>u|1=>i|_=>n end).
  assert (HA:forall j,j<3->derives G (Le (a j) (Add V B))).
  { intros [|[|[|j]]] Hj;try lia;unfold a.
    - eapply transitive;[exact (reflects G _ _ (field_bound G R (Succ B) Lookup [D;i;u] 2 HF))|apply extend_left].
    - eapply transitive;[exact (reflects G _ _ (field_bound G R (Succ B) Lookup [D;i;u] 1 HF))|apply extend_left].
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ V) (slot Wf) [n;D] 0 HW))|apply extend_right]. }
  pose proof (assigned 3 G (Add V B) _ a HA HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HW) HF).
Defined.
Definition prior_value G V B Z R T U D d (HP:derives G (before (property V B Z R T U) D))
  (HD:derives G (Le (Succ d) D)) : derives G (at_code V B Z R T U d).
Proof. pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticNormalLookupSyntax.
Print Assumptions ArithmeticNormalLookupSyntax.use_at.
Print Assumptions ArithmeticNormalLookupSyntax.prior_value.
