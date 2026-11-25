(** Bounded numeric-index induction for lookup through environment insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentInsertionProgram.
Module ArithmeticInsertionLookupSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition get T h E i u:=fact T h (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;u].
Definition result Y U k F i u:=And (Imp (Le (Succ i) k) (get U (Succ Y) F i u))
  (Imp (Le k i) (get U (Succ Y) F (Succ i) u)).
Definition point W T V I Y U i k E F u:=Imp (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F)
  (Imp (get T (Succ W) E i u) (result Y U k F i u)).
Definition at_code W T V I Y U i:=alls 4 W
  (point (up 4 W) (up 4 T) (up 4 V) (up 4 I) (up 4 Y) (up 4 U) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T V I Y U:=at_code (shift_term W) (shift_term T) (shift_term V) (shift_term I) (shift_term Y) (shift_term U) (Var 0).
Lemma result_bounded Y U k F i u : bounded (result Y U k F i u).
Proof. apply bounded_and;apply bounded_imp;[constructor|apply fact_bounded|constructor|apply fact_bounded]. Qed.
Lemma point_bounded W T V I Y U i k E F u : bounded (point W T V I Y U i k E F u).
Proof. apply bounded_imp;[apply ArithmeticEnvironmentInsertionProgram.fact_bounded|apply bounded_imp;[apply fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded W T V I Y U i : bounded (at_code W T V I Y U i).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma result_rename Y U k F i u f : rename_formula f (result Y U k F i u)=
  result (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold result,get;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma result_subst Y U k F i u s : subst_formula s (result Y U k F i u)=
  result (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold result,get;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma point_rename W T V I Y U i k E F u f : rename_formula f (point W T V I Y U i k E F u)=
  point (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f I) (rename_term f Y) (rename_term f U)
    (rename_term f i) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f u).
Proof. unfold point,get;cbn [rename_formula];rewrite ArithmeticEnvironmentInsertionProgram.fact_rename,fact_rename,result_rename;reflexivity. Qed.
Lemma point_subst W T V I Y U i k E F u s : subst_formula s (point W T V I Y U i k E F u)=
  point (subst_term s W) (subst_term s T) (subst_term s V) (subst_term s I) (subst_term s Y) (subst_term s U)
    (subst_term s i) (subst_term s k) (subst_term s E) (subst_term s F) (subst_term s u).
Proof. unfold point,get;cbn [subst_formula];rewrite ArithmeticEnvironmentInsertionProgram.fact_subst,fact_subst,result_subst;reflexivity. Qed.
Lemma at_rename W T V I Y U i f : rename_formula f (at_code W T V I Y U i)=
  at_code (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f I) (rename_term f Y) (rename_term f U) (rename_term f i).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T V I Y U i s : subst_formula s (at_code W T V I Y U i)=
  at_code (subst_term s W) (subst_term s T) (subst_term s V) (subst_term s I) (subst_term s Y) (subst_term s U) (subst_term s i).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T V I Y U i : inst i (property W T V I Y U)=at_code W T V I Y U i.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Definition use_at G W T V I Y U i k E F u (HP:derives G (at_code W T V I Y U i))
  (BK:derives G (Le k W)) (BF:derives G (Le F W))
  (HI:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F))
  (HG:derives G (get T (Succ W) E i u)) : derives G (result Y U k F i u).
Proof.
  pose (a:=fun z=>match z with 0=>u|1=>F|2=>E|_=>k end).
  assert (HA:forall z,z<4->derives G (Le (a z) W)).
  { intros [|[|[|[|z]]]] Hz;try lia;unfold a.
    - apply reflects;exact (field_bound G T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;u] 2 HG).
    - exact BF.
    - apply reflects;exact (field_bound G T (Succ W) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;u] 0 HG).
    - exact BK. }
  pose proof (assigned 4 G W _ a HA HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HI) HG).
Defined.
Definition result_equal G Y U k F i u l H j v
  (HK:derives G (Eq k l)) (HF:derives G (Eq F H)) (HI:derives G (Eq i j)) (HU:derives G (Eq u v))
  (HP:derives G (result Y U k F i u)) : derives G (result Y U l H j v).
Proof.
  pose proof (eq_subst G k l (result (shift_term Y) (shift_term U) (Var 0) (shift_term F) (shift_term i) (shift_term u))) as DK.
  pose proof (eq_subst G F H (result (shift_term Y) (shift_term U) (shift_term l) (Var 0) (shift_term i) (shift_term u))) as DF.
  pose proof (eq_subst G i j (result (shift_term Y) (shift_term U) (shift_term l) (shift_term H) (Var 0) (shift_term u))) as DI.
  pose proof (eq_subst G u v (result (shift_term Y) (shift_term U) (shift_term l) (shift_term H) (shift_term j) (Var 0))) as DU.
  unfold inst in DK,DF,DI,DU;rewrite !result_subst in DK,DF,DI,DU;
    cbn [subst_term replace_zero] in DK,DF,DI,DU;rewrite !instantiate_shift_term in DK,DF,DI,DU.
  exact (DU HU (DI HI (DF HF (DK HK HP)))).
Defined.
End ArithmeticInsertionLookupSyntax.
Print Assumptions ArithmeticInsertionLookupSyntax.use_at.
