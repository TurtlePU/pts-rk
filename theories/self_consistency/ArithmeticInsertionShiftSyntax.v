(** Bounded insertion invariant under actual environment shifts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentInsertionProgram.
Module ArithmeticInsertionShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition shift T h E X:=fact T h (slot EnvShift) [E;X].
Definition inserted J h k X Z:=ArithmeticEnvironmentInsertionProgram.fact J h k X Z.
Definition limit W:=ArithmeticEnvironmentInsertionProgram.query W W W.
Definition point W T V I Y J E k F X Z:=Imp (inserted I (Succ V) k E F)
  (Imp (shift T (Succ W) E X) (Imp (shift T (Succ W) F Z) (inserted J (Succ Y) k X Z))).
Definition at_code W T V I Y J E:=alls 4 W
  (point (up 4 W) (up 4 T) (up 4 V) (up 4 I) (up 4 Y) (up 4 J) (up 4 E) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T V I Y J:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term I) (shift_term Y) (shift_term J) (Var 0).
Lemma point_bounded W T V I Y J E k F X Z : bounded (point W T V I Y J E k F X Z).
Proof. unfold point;repeat apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded W T V I Y J E : bounded (at_code W T V I Y J E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit;rewrite ArithmeticEnvironmentInsertionProgram.query_rename;reflexivity. Qed.
Lemma point_rename W T V I Y J E k F X Z f : rename_formula f (point W T V I Y J E k F X Z)=
  point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f I) (rename_term f Y) (rename_term f J) (rename_term f E) (rename_term f k) (rename_term f F) (rename_term f X) (rename_term f Z).
Proof. unfold point,inserted,shift;cbn [rename_formula];rewrite !ArithmeticEnvironmentInsertionProgram.fact_rename,!fact_rename;reflexivity. Qed.
Lemma at_rename W T V I Y J E f : rename_formula f (at_code W T V I Y J E)=
  at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f I) (rename_term f Y) (rename_term f J) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma limit_subst W s : subst_term s (limit W)=limit (subst_term s W).
Proof. unfold limit;rewrite ArithmeticEnvironmentInsertionProgram.query_subst;reflexivity. Qed.
Lemma point_subst W T V I Y J E k F X Z s : subst_formula s (point W T V I Y J E k F X Z)=
  point (subst_term s W) (subst_term s T) (subst_term s V) (subst_term s I) (subst_term s Y) (subst_term s J) (subst_term s E) (subst_term s k) (subst_term s F) (subst_term s X) (subst_term s Z).
Proof. unfold point,inserted,shift;cbn [subst_formula];rewrite !ArithmeticEnvironmentInsertionProgram.fact_subst,!fact_subst;reflexivity. Qed.
Lemma at_subst W T V I Y J E s : subst_formula s (at_code W T V I Y J E)=
  at_code (subst_term s W) (subst_term s T) (subst_term s V) (subst_term s I) (subst_term s Y) (subst_term s J) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V I Y J E : inst E (property W T V I Y J)=at_code W T V I Y J E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T V I Y J f : rename_formula (lift_rename f) (property W T V I Y J)=
  property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f I) (rename_term f Y) (rename_term f J).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T V I Y J : past (property W T V I Y J)=
  before (property (shift_term W) (shift_term T) (shift_term V) (shift_term I) (shift_term Y) (shift_term J)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G W T V I Y J E a (HP:derives G (before (property W T V I Y J) E))
  (HA:derives G (Le (Succ a) E)) : derives G (at_code W T V I Y J a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition head_bound G W Y k X Z (HK:derives G (Le k W)) (HX:derives G (Le X W))
  (HZ:derives G (Le Z W)) (HC:derives G (Le (limit W) Y)) :
  derives G (Le (ArithmeticEnvironmentInsertionProgram.query k X Z) Y).
Proof. eapply transitive;[|exact HC].
  apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact HK|];
  apply pair_monotone;[exact HX|];apply pair_monotone;[exact HZ|apply reflexive]. Defined.
Definition shift_bound G W T E X (H:derives G (shift T (Succ W) E X)) : derives G (Le X W).
Proof. apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [E;X] 1 H). Defined.
Definition use_at G W T V I Y J E k F X Z (HP:derives G (at_code W T V I Y J E))
  (HK:derives G (Le k W)) (HI:derives G (inserted I (Succ V) k E F))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  derives G (inserted J (Succ Y) k X Z).
Proof.
  pose (a:=fun z=>match z with 0=>Z|1=>X|2=>F|_=>k end).
  assert (HA:forall z,z<4->derives G (Le (a z) W)).
  { intros [|[|[|[|z]]]] Hz;try lia;unfold a.
    - exact (shift_bound G W T F Z HZ).
    - exact (shift_bound G W T E X HX).
    - apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [F;Z] 0 HZ).
    - exact HK. }
  pose proof (assigned 4 G W _ a HA HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HI) HX) HZ).
Defined.
End ArithmeticInsertionShiftSyntax.
Print Assumptions ArithmeticInsertionShiftSyntax.use_at.
