(** Bounded functionality invariant for the auxiliary Typing relation.
    Source-code induction varies the context, scope and both type outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram.
Module ArithmeticTypingFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition point T n k D t A B:=Imp (fact T n (slot Typing) [k;D;t;A])
  (Imp (fact T n (slot Typing) [k;D;t;B]) (Eq A B)).
Definition at_code V T n t:=alls 4 V (point (up 4 T) (up 4 n) (Var 3) (Var 2) (up 4 t) (Var 1) (Var 0)).
Definition property V T n:=at_code (shift_term V) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded T n k D t A B : bounded (point T n k D t A B).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma at_bounded V T n t : bounded (at_code V T n t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename T n k D t A B f : rename_formula f (point T n k D t A B)=
  point (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f D)
    (rename_term f t) (rename_term f A) (rename_term f B).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst T n k D t A B s : subst_formula s (point T n k D t A B)=
  point (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s D)
    (subst_term s t) (subst_term s A) (subst_term s B).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename V T n t f : rename_formula f (at_code V T n t)=
  at_code (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V T n t s : subst_formula s (at_code V T n t)=
  at_code (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V T n t : inst t (property V T n)=at_code V T n t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T n f : rename_formula (lift_rename f) (property V T n)=
  property (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T n : past (property V T n)=
  before (property (shift_term V) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V T t k D A B (HU:derives G (at_code V T (Succ V) t))
  (HF:derives G (fact T (Succ V) (slot Typing) [k;D;t;A]))
  (HK:derives G (fact T (Succ V) (slot Typing) [k;D;t;B])) : derives G (Eq A B).
Proof.
  pose (s:=fun i=>match i with 0=>B|1=>A|2=>D|_=>k end).
  assert (HB:forall i,i<4->derives G (Le (s i) V)).
  { intros [|[|[|[|i]]]] Hi;try lia;unfold s.
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot Typing) [k;D;t;B] 3 HK)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot Typing) [k;D;t;A] 3 HF)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot Typing) [k;D;t;A] 1 HF)).
    - exact (reflects G _ _ (field_bound G T (Succ V) (slot Typing) [k;D;t;A] 0 HF)). }
  pose proof (assigned 4 G V _ s HB HU) as H.
  rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HK).
Defined.
Definition prior_value G V T n t a (HP:derives G (before (property V T n) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code V T n a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticTypingFunctionSyntax.
Print Assumptions ArithmeticTypingFunctionSyntax.use_at.
Print Assumptions ArithmeticTypingFunctionSyntax.prior_value.
