(** Recover serialization using only a capacity for the actual source code.
    The source model and its hidden binary witnesses may be much larger. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticSerializationBounds ArithmeticSerializationSyntax.
Module ArithmeticBinarySerializationRecoverySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax.
Definition point B R W T t b d:=Imp (fact R (Succ B) Binary [t;b;d])
 (Imp (Le (limit t) W) (certificate W T t)).
Definition at_code B R W T t:=alls 2 B
 (point (up 2 B) (up 2 R) (up 2 W) (up 2 T) (up 2 t) (Var 1) (Var 0)).
Definition property B R W T:=at_code (shift_term B) (shift_term R) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded B R W T t b d : bounded (point B R W T t b d).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply certificate_bounded]]. Qed.
Lemma at_bounded B R W T t : bounded (at_code B R W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R W T t b d f : rename_formula f (point B R W T t b d)=
  point (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f b) (rename_term f d).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,certificate_rename,limit_rename;reflexivity. Qed.
Lemma point_subst B R W T t b d s : subst_formula s (point B R W T t b d)=
  point (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s t) (subst_term s b) (subst_term s d).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,certificate_subst,limit_subst;reflexivity. Qed.
Lemma at_rename B R W T t f : rename_formula f (at_code B R W T t)=
  at_code (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B R W T t s : subst_formula s (at_code B R W T t)=
  at_code (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R W T t : inst t (property B R W T)=at_code B R W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R W T f : rename_formula (lift_rename f) (property B R W T)=
  property (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R W T : past (property B R W T)=
  before (property (shift_term B) (shift_term R) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R W T t b d (HP:derives G (at_code B R W T t))
 (HF:derives G (fact R (Succ B) Binary [t;b;d])) (HC:derives G (Le (limit t) W)) :
 derives G (certificate W T t).
Proof.
 pose (f:=fun z=>match z with 0=>d|_=>b end).
 assert (HB:forall z,z<2->derives G (Le (f z) B)).
 { intros [|[|z]] Hz;try lia;unfold f;apply reflects;
 [exact (field_bound G R (Succ B) Binary [t;b;d] 2 HF)|exact (field_bound G R (Succ B) Binary [t;b;d] 1 HF)]. }
 pose proof (assigned 2 G B _ f HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HC).
Defined.
Definition prior_value G B R W T t a (HP:derives G (before (property B R W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code B R W T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition capacity_equal G t u W (HE:derives G (Eq t u)) (HC:derives G (Le (limit t) W)) :
 derives G (Le (limit u) W).
Proof.
 pose proof (eq_subst G t u (Le (limit (Var 0)) (shift_term W))) as H.
 unfold inst in H;cbn [subst_formula] in H;rewrite !limit_subst in H;
 cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HC).
Defined.
End ArithmeticBinarySerializationRecoverySyntax.
Print Assumptions ArithmeticBinarySerializationRecoverySyntax.use_at.
