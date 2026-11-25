(** A shared bounded source-code induction for original numeral and Scope
    facts. The premise order is explicit and does not change either relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticSerializationBounds ArithmeticSerializationSyntax.
Module ArithmeticSerializationTotalitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax.
Definition args (scoped:bool) (t n:term):=if scoped then [n;t] else [t;n].
Definition point op scoped B R W T t n:=Imp (fact R (Succ B) op (args scoped t n)) (certificate W T t).
Definition at_code op scoped B R W T t:=alls 1 B (point op scoped (up 1 B) (up 1 R) (up 1 W) (up 1 T) (up 1 t) (Var 0)).
Definition property op scoped B R W T:=at_code op scoped (shift_term B) (shift_term R) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded op scoped B R W T t n : bounded (point op scoped B R W T t n).
Proof. apply bounded_imp;[apply fact_bounded|apply certificate_bounded]. Qed.
Lemma at_bounded op scoped B R W T t : bounded (at_code op scoped B R W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename op scoped B R W T t n f : rename_formula f (point op scoped B R W T t n)=
  point op scoped (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,certificate_rename;destruct scoped;reflexivity. Qed.
Lemma point_subst op scoped B R W T t n s : subst_formula s (point op scoped B R W T t n)=
  point op scoped (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s t) (subst_term s n).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,certificate_subst;destruct scoped;reflexivity. Qed.
Lemma at_rename op scoped B R W T t f : rename_formula f (at_code op scoped B R W T t)=
  at_code op scoped (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst op scoped B R W T t s : subst_formula s (at_code op scoped B R W T t)=
  at_code op scoped (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst op scoped B R W T t : inst t (property op scoped B R W T)=at_code op scoped B R W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename op scoped B R W T f : rename_formula (lift_rename f) (property op scoped B R W T)=
  property op scoped (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property op scoped B R W T : past (property op scoped B R W T)=
  before (property op scoped (shift_term B) (shift_term R) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G op scoped B R W T t n (HP:derives G (at_code op scoped B R W T t))
  (HF:derives G (fact R (Succ B) op (args scoped t n))) : derives G (certificate W T t).
Proof.
  assert (HB:forall z,z<1->derives G (Le ((fun _=>n) z) B)).
  { intros z Hz;apply reflects;destruct scoped;
      first [exact (field_bound G R (Succ B) op [n;t] 0 HF)|exact (field_bound G R (Succ B) op [t;n] 1 HF)]. }
  pose proof (assigned 1 G B _ (fun _=>n) HB HP) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ H HF).
Defined.
Definition source_capacity G op scoped B R W t n (HC:derives G (Le (limit B) W))
  (HF:derives G (fact R (Succ B) op (args scoped t n))) : derives G (Le (limit t) W).
Proof.
  eapply transitive;[apply limit_monotone,reflects|exact HC].
  destruct scoped;first [exact (field_bound G R (Succ B) op [n;t] 1 HF)|exact (field_bound G R (Succ B) op [t;n] 0 HF)].
Defined.
Definition prior_value G op scoped B R W T t a (HP:derives G (before (property op scoped B R W T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code op scoped B R W T a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticSerializationTotalitySyntax.
Print Assumptions ArithmeticSerializationTotalitySyntax.use_at.
