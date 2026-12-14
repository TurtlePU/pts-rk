(** Bounded Lookup scope property with all context lengths, indices and
    result codes quantified. Source and target carriers remain separate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticLookupScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition at_code B W R T g:=BAll B (BAll (shift_term B) (BAll (shift_term (shift_term B))
  (Imp (fact (shift_term (shift_term (shift_term R))) (Succ (shift_term (shift_term (shift_term B)))) Context
      [Var 2;shift_term (shift_term (shift_term g))])
    (Imp (fact (shift_term (shift_term (shift_term R))) (Succ (shift_term (shift_term (shift_term B)))) Lookup
      [shift_term (shift_term (shift_term g));Var 1;Var 0])
      (fact (shift_term (shift_term (shift_term T))) (Succ (shift_term (shift_term (shift_term W)))) Scope [Var 2;Var 0]))))).
Definition property B W R T:=at_code (shift_term B) (shift_term W) (shift_term R) (shift_term T) (Var 0).
Lemma at_bounded B W R T g : bounded (at_code B W R T g).
Proof. apply bounded_all,bounded_all,bounded_all,bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma at_rename B W R T g f : rename_formula f (at_code B W R T g)=
  at_code (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f g).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst B W R T g s : subst_formula s (at_code B W R T g)=
  at_code (subst_term s B) (subst_term s W) (subst_term s R) (subst_term s T) (subst_term s g).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst B W R T g : inst g (property B W R T)=at_code B W R T g.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B W R T f : rename_formula (lift_rename f) (property B W R T)=
  property (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B W R T : past (property B W R T)=
  before (property (shift_term B) (shift_term W) (shift_term R) (shift_term T)) (Var 0).
Proof. unfold past,insert;rewrite property_rename;reflexivity. Qed.
Ltac instantiated H := cbn [inst subst_formula subst_term replace_zero] in H;
  repeat (progress (rewrite ?fact_subst,?lift_shift,?instantiate_shift_term in H;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H)).
Definition use_at G B W R T g n i t (H:derives G (at_code B W R T g))
  (HC:derives G (fact R (Succ B) Context [n;g])) (HF:derives G (fact R (Succ B) Lookup [g;i;t])) :
  derives G (fact T (Succ W) Scope [n;t]).
Proof.
  assert (HN:derives G (Le n B)) by (apply reflects;exact (field_bound G R (Succ B) Context [n;g] 0 HC)).
  assert (HI:derives G (Le i B)) by (apply reflects;exact (field_bound G R (Succ B) Lookup [g;i;t] 1 HF)).
  assert (HT:derives G (Le t B)) by (apply reflects;exact (field_bound G R (Succ B) Lookup [g;i;t] 2 HF)).
  pose proof (all_elim G _ n H) as H1;instantiated H1.
  pose proof (all_elim G _ i (imp_elim _ _ _ H1 HN)) as H2;instantiated H2.
  pose proof (all_elim G _ t (imp_elim _ _ _ H2 HI)) as H3;instantiated H3.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HT) HC) HF).
Defined.
Definition prior_value G B W R T g a (H:derives G (before (property B W R T) g))
  (HA:derives G (Le (Succ a) g)) : derives G (at_code B W R T a).
Proof. pose proof (use_row G _ g a H HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticLookupScopeSyntax.
Print Assumptions ArithmeticLookupScopeSyntax.use_at.
Print Assumptions ArithmeticLookupScopeSyntax.prior_value.
