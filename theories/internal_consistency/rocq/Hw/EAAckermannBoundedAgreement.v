(** Bounded predicate transfer through actual Ackermann ordinal witnesses.
    The finite free-variable support and the literal H margin are explicit.
    Every inner bounded witness is obtained from the supplied ordinal traces,
    not from a postulated closure or a decoded standard finite model. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation FullNATInterpretation
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeFieldSemantics
  EANativeTowerSemantics EAAckermannModelCarrier EAAckermannModel EAAckermannBits
  EAAckermannOrdinalTrace EAAckermannOrdinalAgreement EAAckermannOrdinalInterval
  EAAckermannOrdinalModel EAAckermannOrdinalAddition HRelationalSemantics
  EAAckermannOrdinalMultiplication EAAckermannOrdinalExponentiation
  HRelationalNaturalClosure HRelationalArithmetic HRelationalArithmeticOperations
  HRelationalArithmeticSemantics SumRelationalSemantics.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Section BoundedAgreement.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Context (c w n B D : er_carrier M) (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z))
  (Hhead : ean_field M c w (eah_value M D z) D)
  (Htrace : ent_tower_trace M c w n B).
Let H := eah_structure M c w n B D z.
Let HH := eah_tower_model M classic HM c w n B D z Hz Hhead Htrace.

Definition eob_related margin arity (rho : er_valuation M) (tau : er_valuation H) :=
  forall i, i < arity ->
    eao_ordinal M (rho i) (eah_value M D (tau i)) /\ hra_domain H margin (tau i).

Lemma eob_order k l a b : eao_ordinal M k (eah_value M D a) ->
  eao_ordinal M l (eah_value M D b) -> (hra_le H a b <-> er_order M k l).
Proof.
  intros Ha Hb. exact (iff_trans (iff_sym (hra_order_template_denote H classic HH a b))
    (eao_model_order M classic HM c w n B D z Hz Hhead Htrace (hrn_pair H a b) k l Ha Hb)).
Qed.

Theorem eob_below_exists margin k b x : eao_ordinal M k (eah_value M D b) ->
  hra_domain H margin b -> er_order M x k ->
  exists a : eah_carrier M D,
    eao_ordinal M x (eah_value M D a) /\ hra_domain H margin a /\ hra_le H a b.
Proof.
  intros Hb Hdomain Hx. destruct (eao_ordinal_downward M classic HM x k (eah_value M D b) Hb Hx)
    as [a [Ha Hab]].
  assert (HaD : ~er_order M D a).
  { intro HDa. apply (eah_value_bound M D b). exact (ean_order_transitive M classic HM D a _ HDa Hab). }
  pose (u := exist (fun a => ~er_order M D a) a HaD).
  assert (Hle : hra_le H u b) by exact (proj2 (eob_order x k u b Ha Hb) Hx).
  exists u. split; [exact Ha|]. split; [|exact Hle].
  exact (hra_domain_downward H classic HH margin u b Hdomain Hle).
Qed.

Theorem eob_below_index k b a : eao_ordinal M k (eah_value M D b) -> hra_le H a b ->
  exists x, er_order M x k /\ eao_ordinal M x (eah_value M D a).
Proof. exact (eao_ordinal_interval M classic HM k (eah_value M D b) (eah_value M D a)). Qed.

Lemma eob_related_extend margin arity rho tau x a : eob_related margin arity rho tau ->
  eao_ordinal M x (eah_value M D a) -> hra_domain H margin a ->
  eob_related margin (S arity) (er_extend M x rho) (er_extend H a tau).
Proof.
  intros Hr Ha HD [|i] Hi; [exact (conj Ha HD)|]. apply Hr. lia.
Qed.

Definition eob_atomic_agreement margin := forall p arity rho tau,
  (match p with Imp _ _ | Not _ | All _ => false | _ => true end) = true ->
  formula_wf TPred p = true -> scoped arity p = true -> eob_related margin arity rho tau ->
  (sum_rel_denote M (fun _ => True) rho p <->
    sum_rel_denote (hra_structure H) (hra_domain H margin) tau p).

Lemma eob_atoms margin
  (mul_agree : forall k l m (a b d : eah_carrier M D),
    eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
    eao_ordinal M m (eah_value M D d) ->
    (hra_mul H a b d <-> er_multiplication M k l m))
  (exp_agree : forall k l (a b : eah_carrier M D),
    eao_ordinal M k (eah_value M D a) -> eao_ordinal M l (eah_value M D b) ->
    (hra_exp H a b <-> er_exponent M k l)) : eob_atomic_agreement margin.
Proof.
  intros p arity rho tau Hat Hw Hs Hr.
  destruct p as [t u|r t|r t u|r t u v|p q|p|p]; try discriminate.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->].
    cbn [scoped scoped_term] in Hs. apply andb_true_iff in Hs as [Hi Hj].
    apply Nat.ltb_lt in Hi, Hj. destruct (Hr i Hi) as [Hiord _], (Hr j Hj) as [Hjord _].
    exact (eao_ordinal_equal M classic HM (rho i) (rho j) _ _ Hiord Hjord).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    cbn [scoped scoped_term] in Hs. apply Nat.ltb_lt in Hs. destruct (Hr i Hs) as [Hiord _].
    exact (iff_sym (eao_model_zero M classic HM c w n B D z Hz Hhead Htrace
      (fun _ => tau i) (rho i) Hiord)).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->].
    cbn [scoped scoped_term] in Hs. apply andb_true_iff in Hs as [Hi Hj].
    apply Nat.ltb_lt in Hi, Hj. destruct (Hr i Hi) as [Hiord _], (Hr j Hj) as [Hjord _].
    destruct r as [|[|r]].
    + exact (iff_sym (eob_order (rho i) (rho j) (tau i) (tau j) Hiord Hjord)).
    + exact (iff_sym (eao_model_successor M classic HM c w n B D z Hz Hhead Htrace
        (hrn_pair H (tau i) (tau j)) (rho i) (rho j) Hiord Hjord)).
    + exact (iff_sym (exp_agree (rho i) (rho j) (tau i) (tau j) Hiord Hjord)).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->], (predicate_term_is_variable u Hu) as [j ->],
      (predicate_term_is_variable v Hv) as [k ->].
    cbn [scoped scoped_term] in Hs. repeat rewrite andb_true_iff in Hs. destruct Hs as [[Hi Hj] Hk].
    apply Nat.ltb_lt in Hi, Hj, Hk.
    destruct (Hr i Hi) as [Hiord _], (Hr j Hj) as [Hjord _], (Hr k Hk) as [Hkord _].
    destruct r.
    + exact (iff_sym (eoa_add_agreement M classic HM c w n B D z Hz Hhead Htrace
        (rho i) (rho j) (rho k) (tau i) (tau j) (tau k) Hiord Hjord Hkord)).
    + exact (iff_sym (mul_agree (rho i) (rho j) (rho k) (tau i) (tau j) (tau k) Hiord Hjord Hkord)).
Qed.

Theorem eob_bounded_of_atoms margin : eob_atomic_agreement margin -> forall p,
  bounded p -> formula_wf TPred p = true -> forall arity rho tau,
  scoped arity p = true -> eob_related margin arity rho tau ->
  (sum_rel_denote M (fun _ => True) rho p <->
    sum_rel_denote (hra_structure H) (hra_domain H margin) tau p).
Proof.
  intros atoms p Hb. induction Hb; intros Hw arity rho tau Hs Hr.
  1-4: apply (atoms _ arity rho tau); [reflexivity|exact Hw|exact Hs|exact Hr].
  - cbn [sum_rel_denote]. now rewrite (IHHb Hw arity rho tau Hs Hr).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hsp Hsq].
    cbn [sum_rel_denote]. now rewrite (IHHb1 Hp arity rho tau Hsp Hr), (IHHb2 Hq arity rho tau Hsq Hr).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hbound Hsp].
    cbn [scoped scoped_term] in Hbound. apply Nat.ltb_lt in Hbound.
    destruct (Hr j Hbound) as [Hord Hdomain].
    change ((forall x, True -> er_order M x (rho j) ->
      sum_rel_denote M (fun _ => True) (er_extend M x rho) p) <->
      forall a, hra_domain H margin a -> hra_le H a (tau j) ->
      sum_rel_denote (hra_structure H) (hra_domain H margin) (er_extend H a tau) p).
    split.
    + intros Hall a Ha Hab. destruct (eob_below_index (rho j) (tau j) a Hord Hab) as [x [Hx Hax]].
      apply (proj1 (IHHb Hp (S arity) (er_extend M x rho) (er_extend H a tau) Hsp
        (eob_related_extend margin arity rho tau x a Hr Hax Ha))). exact (Hall x I Hx).
    + intros Hall x _ Hx. destruct (eob_below_exists margin (rho j) (tau j) x Hord Hdomain Hx)
        as [a [Hax [Ha Hab]]].
      apply (proj2 (IHHb Hp (S arity) (er_extend M x rho) (er_extend H a tau) Hsp
        (eob_related_extend margin arity rho tau x a Hr Hax Ha))). exact (Hall a Ha Hab).
Qed.

Theorem eob_translation_of_atoms margin : eob_atomic_agreement margin -> forall p,
  bounded p -> formula_wf TPred p = true -> forall arity rho tau,
  scoped arity p = true -> eob_related margin arity rho tau ->
  (sum_rel_denote M (fun _ => True) rho p <-> er_formula_denote H tau (full_nat_translation margin p)).
Proof.
  intros atoms p Hb Hw arity rho tau Hs Hr.
  exact (iff_trans (eob_bounded_of_atoms margin atoms p Hb Hw arity rho tau Hs Hr)
    (iff_sym (hra_interpretation_denote H classic HH margin p Hw tau))).
Qed.

Theorem eob_native_atoms margin : eob_atomic_agreement margin.
Proof.
  exact (eob_atoms margin
    (eom_mul_agreement M classic HM c w n B D z Hz Hhead Htrace)
    (eoe_exp_agreement M classic HM c w n B D z Hz Hhead Htrace)).
Qed.

(** All arithmetic and bounded-witness premises have been discharged by
    native proofs. Only the actual model resource and the finitely many
    represented parameters with their requested literal margin remain. *)
Theorem eob_bounded_agreement margin p : bounded p -> formula_wf TPred p = true ->
  forall arity rho tau, scoped arity p = true -> eob_related margin arity rho tau ->
  (sum_rel_denote M (fun _ => True) rho p <->
    er_formula_denote H tau (full_nat_translation margin p)).
Proof. exact (eob_translation_of_atoms margin (eob_native_atoms margin) p). Qed.

End BoundedAgreement.
Print Assumptions eob_below_exists.
Print Assumptions eob_below_index.
Print Assumptions eob_bounded_of_atoms.
Print Assumptions eob_native_atoms.
Print Assumptions eob_bounded_agreement.
