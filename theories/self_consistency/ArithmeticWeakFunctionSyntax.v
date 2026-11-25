(** Bounded weak-head functionality at a fixed source term. All varying
    scope/certificate/output parameters are quantified; their bounds come
    from the guarded auxiliary facts, not from an assumed history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram.
Module ArithmeticWeakFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition point T n k x d e u v:=Imp (fact T n (slot WeakTarget) [k;x;d;u])
  (Imp (fact T n (slot WeakTarget) [k;x;e;v]) (Eq u v)).
Definition at_code V T n x:=alls 5 V (point (up 5 T) (up 5 n) (Var 4) (up 5 x) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property V T n:=at_code (shift_term V) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded T n k x d e u v : bounded (point T n k x d e u v).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma at_bounded V T n x : bounded (at_code V T n x).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename T n k x d e u v f : rename_formula f (point T n k x d e u v)=
  point (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f x)
    (rename_term f d) (rename_term f e) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst T n k x d e u v s : subst_formula s (point T n k x d e u v)=
  point (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s x)
    (subst_term s d) (subst_term s e) (subst_term s u) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename V T n x f : rename_formula f (at_code V T n x)=
  at_code (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f x).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst V T n x s : subst_formula s (at_code V T n x)=
  at_code (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s x).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V T n x : inst x (property V T n)=at_code V T n x.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T n f : rename_formula (lift_rename f) (property V T n)=
  property (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T n : past (property V T n)=before (property (shift_term V) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V T x k d e u v (HU:derives G (at_code V T (Succ V) x))
  (HF:derives G (fact T (Succ V) (slot WeakTarget) [k;x;d;u]))
  (HK:derives G (fact T (Succ V) (slot WeakTarget) [k;x;e;v])) : derives G (Eq u v).
Proof.
  pose (a:=fun i=>match i with 0=>v|1=>u|2=>e|3=>d|_=>k end).
  assert (HB:forall i,i<5->derives G (Le (a i) V)).
  { intros [|[|[|[|[|i]]]]] Hi;try lia;unfold a;
    first [exact (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [k;x;e;v] 3 HK))
    |exact (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [k;x;d;u] 3 HF))
    |exact (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [k;x;e;v] 2 HK))
    |exact (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [k;x;d;u] 2 HF))
    |exact (reflects G _ _ (field_bound G T (Succ V) (slot WeakTarget) [k;x;d;u] 0 HF))]. }
  pose proof (assigned 5 G V _ a HB HU) as H.
  rewrite point_subst,!assign_up in H.
  change (derives G (point T (Succ V) k x d e u v)) in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HK).
Defined.
Definition prior_value G V T n x a (HP:derives G (before (property V T n) x))
  (HA:derives G (Le (Succ a) x)) : derives G (at_code V T n a).
Proof. pose proof (use_row G _ x a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticWeakFunctionSyntax.
Print Assumptions ArithmeticWeakFunctionSyntax.use_at.
Print Assumptions ArithmeticWeakFunctionSyntax.prior_value.
