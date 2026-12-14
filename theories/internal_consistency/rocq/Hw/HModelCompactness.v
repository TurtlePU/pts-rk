(** Compactness for open H formulas with one shared valuation.
    A nullary symbol names each free variable. The reduct retains exactly the
    original equality, membership, and hierarchy interpretations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia Vectors.Vector.
From Hw Require Import Syntax Hilbert Theories HSetoidSemantics
  FOLBridgeSyntax HilbertCompleteness HModelCompleteness.
From FOL.Completeness Require Import TarskiCompleteness.
Import ListNotations.
Set Implicit Arguments.

Definition hmc_functions : Core.funcs_signature :=
  {| Core.syms := option nat;
     Core.ar_syms := fun f => match f with None => 1 | Some _ => 0 end |}.
#[local] Existing Instance hmc_functions.
#[local] Existing Instance h_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Definition hmc_term := @Core.term hmc_functions.
Definition hmc_formula := @Core.form hmc_functions h_fol_predicates
  Core.FragmentSyntax.frag_operators Core.falsity_on.

Fixpoint hmc_encode_term (t : HSyntax.term) : hmc_term :=
  match t with
  | HSyntax.Var n => Core.var n
  | HSyntax.Fn1 _ a => Core.func None (h_vec1 (hmc_encode_term a))
  | _ => Core.var 0
  end.

Fixpoint hmc_encode (p : HSyntax.formula) : hmc_formula :=
  match p with
  | HSyntax.Eq a b => Core.atom true (h_vec2 (hmc_encode_term a) (hmc_encode_term b))
  | HSyntax.Rel2 _ a b => Core.atom false (h_vec2 (hmc_encode_term a) (hmc_encode_term b))
  | HSyntax.Imp p q => Core.bin Core.FragmentSyntax.Impl (hmc_encode p) (hmc_encode q)
  | HSyntax.Not p => Core.bin Core.FragmentSyntax.Impl (hmc_encode p) Core.falsity
  | HSyntax.All p => Core.quant Core.FragmentSyntax.All (hmc_encode p)
  | _ => Core.falsity
  end.

Definition hmc_constant (n : nat) : hmc_term :=
  Core.func (Some n) (Vector.nil hmc_term).

Definition hmc_name_free (p : HSyntax.formula) : hmc_formula :=
  Core.subst_form hmc_constant (hmc_encode p).

Definition hmc_close (p : hmc_formula) : hmc_formula :=
  Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p.

Definition hmc_reduct {D : Type}
    (I : @FragmentCore.interp hmc_functions h_fol_predicates D) (d : D)
    : h_setoid_structure :=
  {| hs_carrier := D;
     hs_equality := fun x y => @FragmentCore.i_atom _ _ D I true (h_vec2 x y);
     hs_membership := fun x y => @FragmentCore.i_atom _ _ D I false (h_vec2 x y);
     hs_hierarchy := fun x => @FragmentCore.i_func _ _ D I None (h_vec1 x);
     hs_default := d |}.

Definition hmc_constant_valuation {D : Type}
    (I : @FragmentCore.interp hmc_functions h_fol_predicates D) : nat -> D :=
  fun n => @FragmentCore.i_func _ _ D I (Some n) (Vector.nil D).

Definition hmc_extend (M : h_setoid_structure) (rho : hs_valuation M)
    : @FragmentCore.interp hmc_functions h_fol_predicates (hs_carrier M) :=
  {| FragmentCore.i_func := fun f =>
       match f return Vector.t (hs_carrier M) (Core.ar_syms f) -> hs_carrier M with
       | None => fun v => hs_hierarchy M (Vector.hd v)
       | Some n => fun _ => rho n
       end;
     FragmentCore.i_atom := fun b v =>
       if b then hs_equality M (Vector.hd v) (Vector.hd (Vector.tl v))
       else hs_membership M (Vector.hd v) (Vector.hd (Vector.tl v)) |}.
Arguments hmc_extend M rho : clear implicits.

Lemma hmc_extend_reduct M rho : hmc_reduct (hmc_extend M rho) (hs_default M) = M.
Proof. destruct M. reflexivity. Qed.

Lemma hmc_extend_valuation M rho : hmc_constant_valuation (hmc_extend M rho) = rho.
Proof. reflexivity. Qed.

Theorem hmc_encode_term_denote D I d rho t : HTheory.term_wf HTheory.TH t = true ->
  @FragmentCore.eval hmc_functions h_fol_predicates D I rho (hmc_encode_term t) =
  hs_term_denote (hmc_reduct I d) rho t.
Proof.
  induction t; cbn; intro H; try discriminate; [reflexivity|].
  destruct n; cbn in H; try discriminate. now rewrite IHt.
Qed.

Theorem hmc_encode_denote D I d rho p : HTheory.formula_wf HTheory.TH p = true ->
  (@FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on
      rho (hmc_encode p) <-> hs_formula_denote (hmc_reduct I d) rho p).
Proof.
  revert rho. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho H; cbn in H |- *; try discriminate.
  - apply andb_true_iff in H as [Ha Hb].
    now rewrite (@hmc_encode_term_denote D I d rho a Ha),
      (@hmc_encode_term_denote D I d rho b Hb).
  - destruct r; cbn in H; try discriminate. apply andb_true_iff in H as [Ha Hb].
    now rewrite (@hmc_encode_term_denote D I d rho a Ha),
      (@hmc_encode_term_denote D I d rho b Hb).
  - apply andb_true_iff in H as [Hp Hq]. now rewrite IHp, IHq.
  - now rewrite IHp.
  - split; intros Hall x; apply IHp; [exact H|apply Hall|exact H|apply Hall].
Qed.

Theorem hmc_named_denote D I d rho p : HTheory.formula_wf HTheory.TH p = true ->
  (@FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on
      rho (hmc_name_free p) <->
    hs_formula_denote (hmc_reduct I d) (hmc_constant_valuation I) p).
Proof.
  intro H. unfold hmc_name_free. rewrite FragmentFacts.sat_comp.
  exact (@hmc_encode_denote D I d (hmc_constant_valuation I) p H).
Qed.

Lemma hmc_constant_closed n : @Bounded.bounded_t hmc_functions 0 (hmc_constant n).
Proof. constructor. intros t H. inversion H. Qed.

Theorem hmc_named_closed p : Bounded.closed (hmc_name_free p).
Proof.
  destruct (Bounded.find_bounded (hmc_encode p)) as [n Hn].
  unfold hmc_name_free, Bounded.closed. eapply Bounded.subst_bounded_max; [|exact Hn].
  intros i _. apply hmc_constant_closed.
Qed.

Lemma hmc_capture_sat D I n (p : hmc_formula) rho tau :
  @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on rho
    (Bounded.capture (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p) ->
  @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on
    (h_fol_prefix n tau rho) p.
Proof.
  revert rho. induction n; intros rho H; cbn in *; [exact H|].
  apply IHn. apply H.
Qed.

Theorem hmc_close_sat D I (p : hmc_formula) rho tau :
  @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on rho (hmc_close p) ->
  @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on tau p.
Proof.
  unfold hmc_close, Bounded.close. destruct (Bounded.find_bounded p) as [n Hn]; cbn.
  intro H. pose proof (@hmc_capture_sat D I n p rho tau H) as Hp.
  eapply FragmentFacts.bound_ext; [exact Hn| |exact Hp].
  intros k Hk. symmetry. now apply h_fol_prefix_lt.
Qed.

Theorem hmc_close_intro D I (p : hmc_formula) :
  (forall tau, @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on tau p) ->
  forall rho, @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on rho (hmc_close p).
Proof.
  intro H. unfold hmc_close, Bounded.close. destruct (Bounded.find_bounded p) as [n Hn]; cbn.
  clear Hn. induction n; intros rho; cbn; [apply H|]. intro x. apply IHn.
Qed.

Definition hmc_theory (F : HSyntax.formula -> Prop) (q : hmc_formula) : Prop :=
  (exists a p, HTheory.axiom_formula HTheory.TH a = Some p /\ q = hmc_close (hmc_encode p)) \/
  (exists p, F p /\ q = hmc_name_free p).

Theorem hmc_theory_closed F : Theories.closed_T (hmc_theory F).
Proof.
  intros q [[a [p [Ha ->]]]|[p [Hp ->]]].
  - apply Bounded.close_closed.
  - apply hmc_named_closed.
Qed.

Theorem hmc_theory_reduct F D I rho :
  (forall q, hmc_theory F q ->
    @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on rho q) ->
  hs_model (hmc_reduct I (rho 0)).
Proof.
  intros HT a p Ha tau. apply (proj1 (@hmc_encode_denote D I (rho 0) tau p
    (@HTheory.accepted_axiom_language HTheory.TH a p Ha))).
  eapply hmc_close_sat. apply HT. left. exists a, p. auto.
Qed.

Definition hmc_function_dec (x y : option nat) : Dec.dec (x = y).
Proof. unfold Dec.dec. decide equality. apply Nat.eq_dec. Defined.

Definition hmc_enumerator (n : nat) : option (option nat) :=
  match n with 0 => Some None | S k => Some (Some k) end.

Lemma hmc_enumerator_correct : EnumerabilityFacts.enumerator__T' (option nat) hmc_enumerator.
Proof. intros [n|]; [exists (S n)|exists 0]; reflexivity. Qed.

Definition h_finitely_satisfiable (F : HSyntax.formula -> Prop) : Prop :=
  forall L : list HSyntax.formula, (forall p, List.In p L -> F p) ->
    exists M : h_setoid_structure, hs_model M /\
      exists rho : hs_valuation M, forall p, List.In p L -> hs_formula_denote M rho p.

Lemma hmc_finite_support F (A : list hmc_formula) :
  (forall q, List.In q A -> hmc_theory F q) ->
  exists L : list HSyntax.formula,
    (forall p, List.In p L -> F p) /\
    forall q, List.In q A ->
      (exists a p, HTheory.axiom_formula HTheory.TH a = Some p /\
        q = hmc_close (hmc_encode p)) \/
      (exists p, List.In p L /\ q = hmc_name_free p).
Proof.
  induction A as [|q A IH]; intro HA.
  - exists []. split; intros p H; inversion H.
  - destruct (IH (fun r Hr => HA r (or_intror Hr))) as [L [HL HS]].
    destruct (HA q (or_introl eq_refl)) as [Hax|[p [HF Eq]]].
    + exists L. split; [exact HL|]. intros r [<-|Hr]; [now left|now apply HS].
    + exists (p :: L). split.
      * intros r [<-|Hr]; [exact HF|now apply HL].
      * intros r [<-|Hr].
        -- right. exists p. split; [now left|exact Eq].
        -- destruct (HS r Hr) as [Hax|[s [Hs Es]]]; [now left|].
           right. exists s. split; [now right|exact Es].
Qed.

Lemma hmc_classical (classical : forall P : Prop, ~ ~ P -> P) D
    (I : @FragmentCore.interp hmc_functions h_fol_predicates D) :
  @FragmentCore.classical hmc_functions h_fol_predicates Core.falsity_on D I.
Proof.
  intros rho p q; cbn. intro H. apply classical. intro Hnot. apply Hnot, H.
  intro Hp. exfalso. exact (Hnot Hp).
Qed.

Lemma hmc_finite_model
    (classical : forall P : Prop, ~ ~ P -> P) F :
  (forall p, F p -> HTheory.formula_wf HTheory.TH p = true) ->
  h_finitely_satisfiable F -> forall A : list hmc_formula,
  (forall q, List.In q A -> hmc_theory F q) ->
  exists D : Type, exists I : @FragmentCore.interp hmc_functions h_fol_predicates D,
    exists rho : nat -> D,
      @FragmentCore.classical hmc_functions h_fol_predicates Core.falsity_on D I /\
      forall q, List.In q A ->
        @FragmentCore.sat hmc_functions h_fol_predicates D I Core.falsity_on rho q.
Proof.
  intros HF Hfinite A HA. destruct (hmc_finite_support HA) as [L [HL HS]].
  destruct (Hfinite L HL) as [M [HM [rho Hrho]]].
  exists (hs_carrier M), (hmc_extend M rho), (fun _ => hs_default M).
  split; [now apply hmc_classical|].
  intros q Hq. destruct (HS q Hq) as [[a [p [Ha ->]]]|[p [Hp ->]]].
  - apply hmc_close_intro. intro tau.
    apply (proj2 (@hmc_encode_denote _ (hmc_extend M rho) (hs_default M) tau p
      (@HTheory.accepted_axiom_language HTheory.TH a p Ha))).
    destruct M. exact (HM a p Ha tau).
  - apply (proj2 (@hmc_named_denote _ (hmc_extend M rho) (hs_default M)
      (fun _ => hs_default M) p (HF p (HL p Hp)))).
    destruct M. now apply Hrho.
Qed.

Theorem hmc_consistent
    (classical : forall P : Prop, ~ ~ P -> P) F :
  (forall p, F p -> HTheory.formula_wf HTheory.TH p = true) ->
  h_finitely_satisfiable F -> FragmentND.consistent Core.class (hmc_theory F).
Proof.
  intros HF Hfinite [A [HA Hproof]].
  destruct (@hmc_finite_model classical F HF Hfinite A HA) as [D [I [rho [HC HAtrue]]]].
  exact (@FragmentSoundness.sound_for_classical_model hmc_functions h_fol_predicates
    Core.class Core.falsity_on A Core.falsity D I rho HC Hproof HAtrue).
Qed.

Theorem h_model_compactness
    (classical : forall P : Prop, ~ ~ P -> P) (F : HSyntax.formula -> Prop) :
  (forall p, F p -> HTheory.formula_wf HTheory.TH p = true) ->
  h_finitely_satisfiable F ->
  exists M : h_setoid_structure, hs_model M /\
    exists rho : hs_valuation M, forall p, F p -> hs_formula_denote M rho p.
Proof.
  intros HF Hfinite.
  pose proof (@hmc_consistent classical F HF Hfinite) as Hconsistent.
  pose (I := @model_bot hmc_functions h_fol_predicates
    hmc_function_dec h_fol_predicate_dec
    hmc_enumerator hmc_enumerator_correct
    EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool
    (hmc_theory F) (@hmc_theory_closed F)).
  assert (HT : forall q, hmc_theory F q ->
    @FragmentCore.sat hmc_functions h_fol_predicates hmc_term I Core.falsity_on Core.var q).
  { exact (@valid_T_model_bot hmc_functions h_fol_predicates
      hmc_function_dec h_fol_predicate_dec
      hmc_enumerator hmc_enumerator_correct
      EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool
      (hmc_theory F) (@hmc_theory_closed F) Hconsistent). }
  exists (hmc_reduct I (Core.var 0)). split.
  - exact (@hmc_theory_reduct F hmc_term I Core.var HT).
  - exists (hmc_constant_valuation I). intros p Hp.
    apply (proj1 (@hmc_named_denote hmc_term I (Core.var 0) Core.var p (HF p Hp))).
    apply HT. right. exists p. auto.
Qed.

Lemma hmc_sequence_bound (p : nat -> HSyntax.formula) L :
  (forall q, List.In q L -> exists n, q = p n) ->
  exists N, forall q, List.In q L -> exists n, n <= N /\ q = p n.
Proof.
  induction L as [|q L IH]; intro HL.
  - exists 0. intros r H. inversion H.
  - destruct (HL q (or_introl eq_refl)) as [n En].
    destruct (IH (fun r Hr => HL r (or_intror Hr))) as [N HN].
    exists (Nat.max n N). intros r [<-|Hr].
    + exists n. split; [apply Nat.le_max_l|exact En].
    + destruct (HN r Hr) as [m [Hm Em]]. exists m. split; [|exact Em].
      eapply Nat.le_trans; [exact Hm|apply Nat.le_max_r].
Qed.

Theorem h_model_compactness_sequence
    (classical : forall P : Prop, ~ ~ P -> P) (p : nat -> HSyntax.formula) :
  (forall n, HTheory.formula_wf HTheory.TH (p n) = true) ->
  (forall N, exists M : h_setoid_structure, hs_model M /\
    exists rho : hs_valuation M, forall n, n <= N -> hs_formula_denote M rho (p n)) ->
  exists M : h_setoid_structure, hs_model M /\
    exists rho : hs_valuation M, forall n, hs_formula_denote M rho (p n).
Proof.
  intros Hwf Hfinite.
  assert (HF : h_finitely_satisfiable (fun q => exists n, q = p n)).
  { intros L HL. destruct (hmc_sequence_bound HL) as [N HN].
    destruct (Hfinite N) as [M [HM [rho Hrho]]]. exists M. split; [exact HM|].
    exists rho. intros q Hq. destruct (HN q Hq) as [n [Hn ->]]. now apply Hrho. }
  destruct (@h_model_compactness classical (fun q => exists n, q = p n)) as [M [HM [rho Hrho]]].
  - intros q [n ->]. apply Hwf.
  - exact HF.
  - exists M. split; [exact HM|]. exists rho. intro n. apply Hrho. now exists n.
Qed.

Theorem h_model_compactness_with_fixed_formula
    (classical : forall P : Prop, ~ ~ P -> P) (q : HSyntax.formula)
    (p : nat -> HSyntax.formula) :
  HTheory.formula_wf HTheory.TH q = true ->
  (forall n, HTheory.formula_wf HTheory.TH (p n) = true) ->
  (forall N, exists M : h_setoid_structure, hs_model M /\
    exists rho : hs_valuation M, hs_formula_denote M rho q /\
      forall n, n <= N -> hs_formula_denote M rho (p n)) ->
  exists M : h_setoid_structure, hs_model M /\
    exists rho : hs_valuation M, hs_formula_denote M rho q /\
      forall n, hs_formula_denote M rho (p n).
Proof.
  intros Hq Hp Hfinite.
  pose (sequence := fun n => match n with 0 => q | S k => p k end).
  destruct (@h_model_compactness_sequence classical sequence) as [M [HM [rho Hrho]]].
  - intros [|n]; [exact Hq|apply Hp].
  - intro N. destruct (Hfinite N) as [M [HM [rho [Hqtrue Hptrue]]]].
    exists M. split; [exact HM|]. exists rho. intros [|n] Hn; [exact Hqtrue|].
    apply Hptrue. lia.
  - exists M. split; [exact HM|]. exists rho. split.
    + exact (Hrho 0).
    + intro n. exact (Hrho (S n)).
Qed.

Print Assumptions hmc_named_denote.
Print Assumptions hmc_theory_reduct.
Print Assumptions hmc_consistent.
Print Assumptions h_model_compactness.
Print Assumptions h_model_compactness_sequence.
Print Assumptions h_model_compactness_with_fixed_formula.
