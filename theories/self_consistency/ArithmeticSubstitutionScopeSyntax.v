(** Bounded two-model substitution scope property. Original source operations
    stay in B; replacement and result scopes live in the larger target W. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticSubstitutionScopeSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition point B W R T n k v t u:=Imp (Le k n)
  (Imp (fact R (Succ B) Scope [Succ n;t])
    (Imp (fact T (Succ W) Scope [n;v])
      (Imp (fact R (Succ B) Substitute [k;v;t;u]) (fact T (Succ W) Scope [n;u])))).
Definition at_replacement B W R T n k v t:=BAll B (point (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term n) (shift_term k) (shift_term v) (shift_term t) (Var 0)).
Definition at_cutoff B W R T n k t:=BAll B (at_replacement (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term n) (shift_term k) (Var 0) (shift_term t)).
Definition at_length B W R T n t:=BAll B (at_cutoff (shift_term B) (shift_term W) (shift_term R) (shift_term T) (shift_term n) (Var 0) (shift_term t)).
Definition at_code B W R T t:=BAll B (at_length (shift_term B) (shift_term W) (shift_term R) (shift_term T) (Var 0) (shift_term t)).
Definition property B W R T:=at_code (shift_term B) (shift_term W) (shift_term R) (shift_term T) (Var 0).
Lemma point_bounded B W R T n k v t u : bounded (point B W R T n k v t u).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]]]. Qed.
Lemma at_bounded B W R T t : bounded (at_code B W R T t).
Proof. apply bounded_all,bounded_all,bounded_all,bounded_all,point_bounded. Qed.
Lemma point_rename B W R T n k v t u f : rename_formula f (point B W R T n k v t u)=
  point (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst B W R T n k v t u sigma : subst_formula sigma (point B W R T n k v t u)=
  point (subst_term sigma B) (subst_term sigma W) (subst_term sigma R) (subst_term sigma T) (subst_term sigma n) (subst_term sigma k) (subst_term sigma v) (subst_term sigma t) (subst_term sigma u).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Lemma at_replacement_rename B W R T n k v t f : rename_formula f (at_replacement B W R T n k v t)=
  at_replacement (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f v) (rename_term f t).
Proof. unfold at_replacement,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma at_replacement_subst B W R T n k v t sigma : subst_formula sigma (at_replacement B W R T n k v t)=
  at_replacement (subst_term sigma B) (subst_term sigma W) (subst_term sigma R) (subst_term sigma T) (subst_term sigma n) (subst_term sigma k) (subst_term sigma v) (subst_term sigma t).
Proof. unfold at_replacement,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Lemma at_cutoff_rename B W R T n k t f : rename_formula f (at_cutoff B W R T n k t)=
  at_cutoff (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f t).
Proof. unfold at_cutoff,BAll;cbn [rename_formula rename_term];rewrite at_replacement_rename,!rename_shift;reflexivity. Qed.
Lemma at_cutoff_subst B W R T n k t sigma : subst_formula sigma (at_cutoff B W R T n k t)=
  at_cutoff (subst_term sigma B) (subst_term sigma W) (subst_term sigma R) (subst_term sigma T) (subst_term sigma n) (subst_term sigma k) (subst_term sigma t).
Proof. unfold at_cutoff,BAll;cbn [subst_formula subst_term];rewrite at_replacement_subst,!lift_shift;reflexivity. Qed.
Lemma at_length_rename B W R T n t f : rename_formula f (at_length B W R T n t)=
  at_length (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f n) (rename_term f t).
Proof. unfold at_length,BAll;cbn [rename_formula rename_term];rewrite at_cutoff_rename,!rename_shift;reflexivity. Qed.
Lemma at_length_subst B W R T n t sigma : subst_formula sigma (at_length B W R T n t)=
  at_length (subst_term sigma B) (subst_term sigma W) (subst_term sigma R) (subst_term sigma T) (subst_term sigma n) (subst_term sigma t).
Proof. unfold at_length,BAll;cbn [subst_formula subst_term];rewrite at_cutoff_subst,!lift_shift;reflexivity. Qed.
Lemma at_code_rename B W R T t f : rename_formula f (at_code B W R T t)=
  at_code (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f t).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite at_length_rename,!rename_shift;reflexivity. Qed.
Lemma at_code_subst B W R T t sigma : subst_formula sigma (at_code B W R T t)=
  at_code (subst_term sigma B) (subst_term sigma W) (subst_term sigma R) (subst_term sigma T) (subst_term sigma t).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite at_length_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst B W R T t : inst t (property B W R T)=at_code B W R T t.
Proof. unfold property,inst;rewrite at_code_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B W R T f : rename_formula (lift_rename f) (property B W R T)=
  property (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T).
Proof. unfold property;rewrite at_code_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B W R T : past (property B W R T)=
  before (property (shift_term B) (shift_term W) (shift_term R) (shift_term T)) (Var 0).
Proof. unfold past,insert;rewrite property_rename;reflexivity. Qed.
Definition use_point G B W R T n k v t u (H:derives G (point B W R T n k v t u))
  (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HV:derives G (fact T (Succ W) Scope [n;v])) (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) :
  derives G (fact T (Succ W) Scope [n;u]).
Proof. exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HS) HV) HF). Defined.
Definition instantiate_at_replacement G B W R T n k v t u (H:derives G (at_replacement B W R T n k v t))
  (HB:derives G (Le u B)) : derives G (point B W R T n k v t u).
Proof. pose proof (all_elim G _ u H) as D;cbn [inst subst_formula subst_term replace_zero] in D;
  rewrite point_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;
  exact (imp_elim _ _ _ D HB). Defined.
Definition instantiate_at_cutoff G B W R T n k t v (H:derives G (at_cutoff B W R T n k t))
  (HB:derives G (Le v B)) : derives G (at_replacement B W R T n k v t).
Proof. pose proof (all_elim G _ v H) as D;cbn [inst subst_formula subst_term replace_zero] in D;
  rewrite at_replacement_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;
  exact (imp_elim _ _ _ D HB). Defined.
Definition instantiate_at_length G B W R T n t k (H:derives G (at_length B W R T n t))
  (HB:derives G (Le k B)) : derives G (at_cutoff B W R T n k t).
Proof. pose proof (all_elim G _ k H) as D;cbn [inst subst_formula subst_term replace_zero] in D;
  rewrite at_cutoff_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;
  exact (imp_elim _ _ _ D HB). Defined.
Definition instantiate_at_code G B W R T t n (H:derives G (at_code B W R T t))
  (HB:derives G (Le n B)) : derives G (at_length B W R T n t).
Proof. pose proof (all_elim G _ n H) as D;cbn [inst subst_formula subst_term replace_zero] in D;
  rewrite at_length_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;
  exact (imp_elim _ _ _ D HB). Defined.
Definition use_at G B W R T t n k v u (H:derives G (at_code B W R T t))
  (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
  (HV:derives G (fact T (Succ W) Scope [n;v])) (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) :
  derives G (fact T (Succ W) Scope [n;u]).
Proof.
  assert (HN:derives G (Le n B)) by (apply forget_successor,reflects;exact (field_bound G R (Succ B) Scope [Succ n;t] 0 HS)).
  assert (HKb:derives G (Le k B)) by (apply reflects;exact (field_bound G R (Succ B) Substitute [k;v;t;u] 0 HF)).
  assert (HVb:derives G (Le v B)) by (apply reflects;exact (field_bound G R (Succ B) Substitute [k;v;t;u] 1 HF)).
  assert (HUb:derives G (Le u B)) by (apply reflects;exact (field_bound G R (Succ B) Substitute [k;v;t;u] 3 HF)).
  pose proof (instantiate_at_code G B W R T t n H HN) as H1.
  pose proof (instantiate_at_length G B W R T n t k H1 HKb) as H2.
  pose proof (instantiate_at_cutoff G B W R T n k t v H2 HVb) as H3.
  exact (use_point G B W R T n k v t u (instantiate_at_replacement G B W R T n k v t u H3 HUb) HK HS HV HF).
Defined.
Definition prior_value G B W R T t a (H:derives G (before (property B W R T) t))
  (HA:derives G (Le (Succ a) t)) : derives G (at_code B W R T a).
Proof. pose proof (use_row G _ t a H HA) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticSubstitutionScopeSyntax.
Print Assumptions ArithmeticSubstitutionScopeSyntax.use_at.
Print Assumptions ArithmeticSubstitutionScopeSyntax.prior_value.
