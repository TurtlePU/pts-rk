(** Bounded certificate induction for literal trace coverage. The exponent
    parameter bounds actual intermediate fields separately from table carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax ArithmeticReadbackTraceProgram.
Module ArithmeticReadbackTraceCoverageSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax.
Definition point normal V W T U e k t d v :=
  Imp (fact T (Succ V) (slot (op normal)) [k;t;d;v]) (ArithmeticReadbackTraceProgram.fact W U normal e k t d v).
Definition one_at normal V W T U e d := alls 3 V
  (point normal (up 3 V) (up 3 W) (up 3 T) (up 3 U) (up 3 e) (Var 2) (Var 1) (up 3 d) (Var 0)).
Definition both_at V W T U e d:=And (one_at true V W T U e d) (one_at false V W T U e d).
Definition property V W T U e:=both_at (shift_term V) (shift_term W) (shift_term T) (shift_term U) (shift_term e) (Var 0).
Lemma point_bounded normal V W T U e k t d v : bounded (point normal V W T U e k t d v).
Proof. apply bounded_imp;[apply fact_bounded|apply ArithmeticReadbackTraceProgram.fact_bounded]. Qed.
Lemma one_bounded normal V W T U e d : bounded (one_at normal V W T U e d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma both_bounded V W T U e d : bounded (both_at V W T U e d).
Proof. apply bounded_and;apply one_bounded. Qed.
Lemma point_rename normal V W T U e k t d v f : rename_formula f (point normal V W T U e k t d v)=
  point normal (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f e)
    (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticReadbackTraceProgram.fact_rename;reflexivity. Qed.
Lemma point_subst normal V W T U e k t d v s : subst_formula s (point normal V W T U e k t d v)=
  point normal (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s e)
    (subst_term s k) (subst_term s t) (subst_term s d) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticReadbackTraceProgram.fact_subst;reflexivity. Qed.
Lemma one_rename normal V W T U e d f : rename_formula f (one_at normal V W T U e d)=
  one_at normal (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f e) (rename_term f d).
Proof. unfold one_at;rewrite all_block_rename,point_rename,!up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma one_subst normal V W T U e d s : subst_formula s (one_at normal V W T U e d)=
  one_at normal (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s e) (subst_term s d).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma both_rename V W T U e d f : rename_formula f (both_at V W T U e d)=
  both_at (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f e) (rename_term f d).
Proof. unfold both_at;cbn [rename_formula];rewrite !one_rename;reflexivity. Qed.
Lemma both_subst V W T U e d s : subst_formula s (both_at V W T U e d)=
  both_at (subst_term s V) (subst_term s W) (subst_term s T) (subst_term s U) (subst_term s e) (subst_term s d).
Proof. unfold both_at;cbn [subst_formula];rewrite !one_subst;reflexivity. Qed.
Lemma property_inst V W T U e d : inst d (property V W T U e)=both_at V W T U e d.
Proof. unfold property,inst;rewrite both_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V W T U e f : rename_formula (lift_rename f) (property V W T U e)=
  property (rename_term f V) (rename_term f W) (rename_term f T) (rename_term f U) (rename_term f e).
Proof. unfold property;rewrite both_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V W T U e : past (property V W T U e)=
  before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U) (shift_term e)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_one G normal V W T U e k t d v (HU:derives G (one_at normal V W T U e d))
  (HF:derives G (fact T (Succ V) (slot (op normal)) [k;t;d;v])) :
  derives G (ArithmeticReadbackTraceProgram.fact W U normal e k t d v).
Proof.
  pose (s:=fun i=>match i with 0=>v|1=>t|_=>k end).
  assert (HB:forall i,i<3->derives G (Le (s i) V)).
  { intros [|[|[|i]]] Hi;try lia;unfold s;
    first [exact (reflects G _ _ (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 3 HF))
          |exact (reflects G _ _ (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 1 HF))
          |exact (reflects G _ _ (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 0 HF))]. }
  pose proof (assigned 3 G V _ s HB HU) as H.
  rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_one G normal V W T U e d a (HP:derives G (before (property V W T U e) d))
  (HA:derives G (Le (Succ a) d)) : derives G (one_at normal V W T U e a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;
  destruct normal;[eapply and_left|eapply and_right];exact H. Defined.
End ArithmeticReadbackTraceCoverageSyntax.
Print Assumptions ArithmeticReadbackTraceCoverageSyntax.use_one.
Print Assumptions ArithmeticReadbackTraceCoverageSyntax.prior_one.
