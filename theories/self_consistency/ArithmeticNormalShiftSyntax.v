(** Joint invariant for normal-form preservation by original Shift.
    Quantified fields use the sum of the two carriers. Original Scope and
    the combined normal-query bounds are separate explicit premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds.
Module ArithmeticNormalShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds.ArithmeticNormalCallBounds.
Definition point normal V W R T n k t u:=
  Imp (fact T (Succ V) (slot (normal_op normal)) [n;t])
    (Imp (fact R (Succ W) Shift [k;t;u])
      (Imp (Le (invoke Scope [Succ n;u]) W)
        (Imp (Le (both_head (Succ n) u) V) (fact T (Succ V) (slot (normal_op normal)) [Succ n;u])))).
Definition at_code normal V W R T t:=alls 3 (Add V W)
  (point normal (up 3 V) (up 3 W) (up 3 R) (up 3 T) (Var 2) (Var 1) (up 3 t) (Var 0)).
Definition joint V W R T t:=And (at_code false V W R T t) (at_code true V W R T t).
Definition property V W R T:=joint (shift_term V) (shift_term W) (shift_term R) (shift_term T) (Var 0).
Lemma point_bounded normal V W R T n k t u : bounded (point normal V W R T n k t u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|]].
  apply bounded_imp;[constructor|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma at_bounded normal V W R T t : bounded (at_code normal V W R T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded V W R T t : bounded (joint V W R T t).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma point_rename normal V W R T n k t u f : rename_formula f (point normal V W R T n k t u)=
  point normal (rename_term f V) (rename_term f W) (rename_term f R) (rename_term f T)
    (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename,both_rename;reflexivity. Qed.
Lemma point_subst normal V W R T n k t u s : subst_formula s (point normal V W R T n k t u)=
  point normal (subst_term s V) (subst_term s W) (subst_term s R) (subst_term s T)
    (subst_term s n) (subst_term s k) (subst_term s t) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst,both_subst;reflexivity. Qed.
Lemma at_rename normal V W R T t f : rename_formula f (at_code normal V W R T t)=
  at_code normal (rename_term f V) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst normal V W R T t s : subst_formula s (at_code normal V W R T t)=
  at_code normal (subst_term s V) (subst_term s W) (subst_term s R) (subst_term s T) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_rename V W R T t f : rename_formula f (joint V W R T t)=
  joint (rename_term f V) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V W R T t s : subst_formula s (joint V W R T t)=
  joint (subst_term s V) (subst_term s W) (subst_term s R) (subst_term s T) (subst_term s t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V W R T t : inst t (property V W R T)=joint V W R T t.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W R T f : rename_formula (lift_rename f) (property V W R T)=
  property (rename_term f V) (rename_term f W) (rename_term f R) (rename_term f T).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V W R T : past (property V W R T)=
  before (property (shift_term V) (shift_term W) (shift_term R) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G normal V W R T t n k u (HU:derives G (at_code normal V W R T t))
  (HN:derives G (fact T (Succ V) (slot (normal_op normal)) [n;t]))
  (HS:derives G (fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  derives G (fact T (Succ V) (slot (normal_op normal)) [Succ n;u]).
Proof.
  pose (a:=fun i=>match i with 0=>u|1=>k|_=>n end).
  assert (HA:forall i,i<3->derives G (Le (a i) (Add V W))).
  { intros [|[|[|i]]] Hi;try lia;unfold a.
    - eapply transitive;[exact (reflects G _ _ (field_bound G R (Succ W) Shift [k;t;u] 2 HS))|apply extend_left].
    - eapply transitive;[exact (reflects G _ _ (field_bound G R (Succ W) Shift [k;t;u] 0 HS))|apply extend_left].
    - eapply transitive;[exact (reflects G _ _ (field_bound G T (Succ V) (slot (normal_op normal)) [n;t] 0 HN))|apply extend_right]. }
  pose proof (assigned 3 G (Add V W) _ a HA HU) as H.
  rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HN) HS) HB) HC).
Defined.
Definition prior_value G normal V W R T t a (HP:derives G (before (property V W R T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code normal V W R T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;
  destruct normal;[eapply and_right|eapply and_left];exact H. Defined.
End ArithmeticNormalShiftSyntax.
Print Assumptions ArithmeticNormalShiftSyntax.use_at.
Print Assumptions ArithmeticNormalShiftSyntax.prior_value.
