(** Shared bounded source-code induction for weak-step exclusion and
    readback identity of normal/atomic inputs. Both properties retain the
    literal auxiliary facts and their carrier guards. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.
Module ArithmeticNormalReadSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Inductive mode:=
| WeakExclusion
| ReadIdentity.
Definition other q normal:=match q with WeakExclusion=>WeakTarget|ReadIdentity=>op normal end.
Definition outcome q t u:=match q with WeakExclusion=>Bot|ReadIdentity=>Eq t u end.
Definition point q normal T n k t d u:=Imp (fact T n (slot (normal_op normal)) [k;t])
  (Imp (fact T n (slot (other q normal)) [k;t;d;u]) (outcome q t u)).
Definition at_code q normal V T n t:=alls 3 V (point q normal (up 3 T) (up 3 n) (Var 2) (up 3 t) (Var 1) (Var 0)).
Definition joint q V T n t:=And (at_code q false V T n t) (at_code q true V T n t).
Definition property q V T n:=joint q (shift_term V) (shift_term T) (shift_term n) (Var 0).
Lemma point_bounded q normal T n k t d u : bounded (point q normal T n k t d u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|destruct q;constructor]]. Qed.
Lemma at_bounded q normal V T n t : bounded (at_code q normal V T n t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded q V T n t : bounded (joint q V T n t).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma point_rename q normal T n k t d u f : rename_formula f (point q normal T n k t d u)=
  point q normal (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;destruct q;reflexivity. Qed.
Lemma point_subst q normal T n k t d u s : subst_formula s (point q normal T n k t d u)=
  point q normal (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s t) (subst_term s d) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;destruct q;reflexivity. Qed.
Lemma at_rename q normal V T n t f : rename_formula f (at_code q normal V T n t)=
  at_code q normal (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst q normal V T n t s : subst_formula s (at_code q normal V T n t)=
  at_code q normal (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_rename q V T n t f : rename_formula f (joint q V T n t)=
  joint q (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst q V T n t s : subst_formula s (joint q V T n t)=
  joint q (subst_term s V) (subst_term s T) (subst_term s n) (subst_term s t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst q V T n t : inst t (property q V T n)=joint q V T n t.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename q V T n f : rename_formula (lift_rename f) (property q V T n)=
  property q (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property q V T n : past (property q V T n)=
  before (property q (shift_term V) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G q normal V T t k d u (HP:derives G (at_code q normal V T (Succ V) t))
  (HF:derives G (fact T (Succ V) (slot (normal_op normal)) [k;t]))
  (HK:derives G (fact T (Succ V) (slot (other q normal)) [k;t;d;u])) : derives G (outcome q t u).
Proof.
  pose (a:=fun j=>match j with 0=>u|1=>d|_=>k end).
  assert (HA:forall j,j<3->derives G (Le (a j) V)).
  { intros [|[|[|j]]] Hj;try lia;unfold a;apply reflects;
      first [exact (field_bound G T (Succ V) (slot (other q normal)) [k;t;d;u] 3 HK)|
        exact (field_bound G T (Succ V) (slot (other q normal)) [k;t;d;u] 2 HK)|
        exact (field_bound G T (Succ V) (slot (other q normal)) [k;t;d;u] 0 HK)]. }
  pose proof (assigned 3 G V _ a HA HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HK).
Defined.
Definition prior_value G q normal V T n t a (HP:derives G (before (property q V T n) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code q normal V T n a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;
  destruct normal;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)]. Defined.
End ArithmeticNormalReadSyntax.
Print Assumptions ArithmeticNormalReadSyntax.use_at.
Print Assumptions ArithmeticNormalReadSyntax.prior_value.
