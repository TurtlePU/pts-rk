(** Bounded context-code induction for the original scope of an auxiliary
    well-formed context. The context length is quantified at each step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.
Module ArithmeticWellFormedScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition point V W T U n D:=Imp (fact T (Succ V) (slot Wf) [n;D])
  (Imp (Le (invoke Context [n;D]) W) (fact U (Succ W) Context [n;D])).
Definition at_code V W T U D:=alls 1 V (point (up 1 V) (up 1 W) (up 1 T) (up 1 U) (Var 0) (up 1 D)).
Definition property V W T U:=at_code (shift_term V) (shift_term W) (shift_term T) (shift_term U) (Var 0).
Lemma point_bounded V W T U n D : bounded (point V W T U n D).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma at_bounded V W T U D : bounded (at_code V W T U D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V W T U n D f : rename_formula f (point V W T U n D)=
  point (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f n) (rename_term f D).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst V W T U n D s : subst_formula s (point V W T U n D)=
  point (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s n) (subst_term s D).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename V W T U D f : rename_formula f (at_code V W T U D)=
  at_code (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V W T U D s : subst_formula s (at_code V W T U D)=
  at_code (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V W T U D : inst D (property V W T U)=at_code V W T U D.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T U f : rename_formula (lift_rename f) (property V W T U)=
  property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V W T U : past (property V W T U)=
  before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V W T U D n (HP:derives G (at_code V W T U D))
  (HF:derives G (fact T (Succ V) (slot Wf) [n;D])) (HB:derives G (Le (invoke Context [n;D]) W)) :
  derives G (fact U (Succ W) Context [n;D]).
Proof.
  assert (HN:forall j,j<1->derives G (Le n V)) by
    (intros;apply reflects;exact (field_bound G T (Succ V) (slot Wf) [n;D] 0 HF)).
  pose proof (assigned 1 G V _ (fun _=>n) HN HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G V W T U D d (HP:derives G (before (property V W T U) D))
  (HD:derives G (Le (Succ d) D)) : derives G (at_code V W T U d).
Proof. pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticWellFormedScopeSyntax.
Print Assumptions ArithmeticWellFormedScopeSyntax.use_at.
Print Assumptions ArithmeticWellFormedScopeSyntax.prior_value.
