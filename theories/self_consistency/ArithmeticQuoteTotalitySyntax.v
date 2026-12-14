(** Joint bounded source induction for existence of identity-readback
    scripts on normal and atomic-normal inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax ArithmeticQuoteOutputSyntax.
Module ArithmeticQuoteTotalitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax.
Definition point normal V T Z U n t:=Imp (fact T (Succ V) (slot (normal_op normal)) [n;t]) (certificate normal Z U n t).
Definition at_code normal V T Z U t:=alls 1 V
  (point normal (up 1 V) (up 1 T) (up 1 Z) (up 1 U) (Var 0) (up 1 t)).
Definition joint V T Z U t:=And (at_code false V T Z U t) (at_code true V T Z U t).
Definition property V T Z U:=joint (shift_term V) (shift_term T) (shift_term Z) (shift_term U) (Var 0).
Lemma point_bounded normal V T Z U n t : bounded (point normal V T Z U n t).
Proof. apply bounded_imp;[apply fact_bounded|apply certificate_bounded]. Qed.
Lemma at_bounded normal V T Z U t : bounded (at_code normal V T Z U t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma joint_bounded V T Z U t : bounded (joint V T Z U t).
Proof. apply bounded_and;apply at_bounded. Qed.
Lemma point_rename normal V T Z U n t f : rename_formula f (point normal V T Z U n t)=
  point normal (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f U) (rename_term f n) (rename_term f t).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst normal V T Z U n t f : subst_formula f (point normal V T Z U n t)=
  point normal (subst_term f V) (subst_term f T) (subst_term f Z) (subst_term f U) (subst_term f n) (subst_term f t).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,certificate_subst;reflexivity. Qed.
Lemma at_rename normal V T Z U t f : rename_formula f (at_code normal V T Z U t)=
  at_code normal (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f U) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst normal V T Z U t f : subst_formula f (at_code normal V T Z U t)=
  at_code normal (subst_term f V) (subst_term f T) (subst_term f Z) (subst_term f U) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma joint_rename V T Z U t f : rename_formula f (joint V T Z U t)=
  joint (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f U) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !at_rename;reflexivity. Qed.
Lemma joint_subst V T Z U t f : subst_formula f (joint V T Z U t)=
  joint (subst_term f V) (subst_term f T) (subst_term f Z) (subst_term f U) (subst_term f t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst V T Z U t : inst t (property V T Z U)=joint V T Z U t.
Proof. unfold property,inst;rewrite joint_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T Z U f : rename_formula (lift_rename f) (property V T Z U)=
  property (rename_term f V) (rename_term f T) (rename_term f Z) (rename_term f U).
Proof. unfold property;rewrite joint_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T Z U : past (property V T Z U)=
  before (property (shift_term V) (shift_term T) (shift_term Z) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G normal V T Z U n t (HP:derives G (at_code normal V T Z U t))
  (HF:derives G (fact T (Succ V) (slot (normal_op normal)) [n;t])) : derives G (certificate normal Z U n t).
Proof.
  assert (HB:forall z,z<1->derives G (Le ((fun _=>n) z) V)).
  { intros z Hz;apply reflects;exact (field_bound G T (Succ V) (slot (normal_op normal)) [n;t] 0 HF). }
  pose proof (assigned 1 G V _ (fun _=>n) HB HP) as H;rewrite point_subst,!assign_up in H.
  exact (imp_elim _ _ _ H HF).
Defined.
Definition prior_value G normal V T Z U t a (HP:derives G (before (property V T Z U) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code normal V T Z U a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;
  destruct normal;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)]. Defined.
End ArithmeticQuoteTotalitySyntax.
Print Assumptions ArithmeticQuoteTotalitySyntax.use_at.
