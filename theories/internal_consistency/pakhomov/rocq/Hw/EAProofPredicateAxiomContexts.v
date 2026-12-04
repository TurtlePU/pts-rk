(** A checked compiler for finite, typed axiom contexts.  The context
    records contain proved equations for the frozen tag and generated claim;
    the concrete instances are supplied in the direct-axiom module. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns
  EAProofSyntaxPatternSemantics EAProofSyntaxH EAProofSyntaxHCorrect
  EAProofPredicateHilbertBindings EAProofPredicateAxiomBindings.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_slot k i := if Nat.ltb i k then i else 0%nat.
Lemma eap_slot_bound k i : (0 < k)%nat -> (eap_slot k i < k)%nat.
Proof. intro H. unfold eap_slot. destruct (Nat.ltb i k) eqn:E; [now apply Nat.ltb_lt in E | exact H]. Qed.
Lemma eap_slot_local k i : (i < k)%nat -> eap_slot k i = i.
Proof. intro H. unfold eap_slot. now rewrite (proj2 (Nat.ltb_lt i k) H). Qed.

Fixpoint eap_fields_formula k (G : term -> formula) :=
  match k with O => Eq zero zero | S j => And (G (Var j)) (eap_fields_formula j G) end.
Lemma eap_fields_bounded k G : (forall t, bounded (G t)) -> bounded (eap_fields_formula k G).
Proof. intro H. induction k; cbn; [apply B_Eq | apply arithmetic_bounded_and; auto]. Qed.
Lemma eap_fields_language k G :
  (forall t, term_wf TEA t = true -> formula_wf TEA (G t) = true) ->
  formula_wf TEA (eap_fields_formula k G) = true.
Proof. intro H. induction k; cbn [eap_fields_formula And formula_wf];
  [reflexivity | rewrite H, IHk; reflexivity]. Qed.
Lemma eap_fields_denote rho k G (P : N -> Prop) :
  (forall t, bounded (G t)) ->
  (forall rho t, formula_denote rho (G t) <-> P (term_denote rho t)) ->
  (formula_denote rho (eap_fields_formula k G) <-> forall i, (i < k)%nat -> P (rho i)).
Proof.
  intros HB HG. induction k as [|k IH]; cbn [eap_fields_formula].
  - cbn [formula_denote term_denote zero]. split; [intros; lia | reflexivity].
  - rewrite conjunction_denote by (apply bounded_formula_denote_dec;
      first [apply HB | apply eap_fields_bounded, HB]).
    rewrite HG, IH. cbn [term_denote]. split.
    + intros [Hk Hi] i Hlt. destruct (Nat.eq_dec i k); [now subst | apply Hi; lia].
    + intro H. split; [apply H; lia | intros i Hi; apply H; lia].
Qed.

Lemma eap_finite_choices (X : Type) (default : X) k (P : nat -> X -> Prop) :
  (forall i, (i < k)%nat -> exists x, P i x) -> exists f : nat -> X,
    forall i, (i < k)%nat -> P i (f i).
Proof.
  induction k as [|k IH]; intro H.
  - exists (fun _ => default). intros; lia.
  - destruct (H k ltac:(lia)) as [x Hx].
    destruct (IH ltac:(intros i Hi; apply H; lia)) as [f Hf].
    exists (fun i => if Nat.eqb i k then x else f i). intros i Hi.
    destruct (Nat.eqb i k) eqn:E; [apply Nat.eqb_eq in E; now subst |].
    apply Hf. apply Nat.eqb_neq in E. lia.
Qed.

Record eap_axiom_context (X : Type) (enc : X -> code_tree) (wf : X -> bool) : Type := {
  eac_count : nat;
  eac_count_positive : (0 < eac_count)%nat;
  eac_tag_pattern : eap_pattern;
  eac_claim_pattern : eap_pattern;
  eac_tag : (nat -> X) -> axiom_tag;
  eac_claim : (nat -> X) -> formula;
  eac_tag_tree : forall f,
    eap_pattern_tree (fun i => enc (f i)) (fun _ => 0%nat) eac_tag_pattern = enc_axiom (eac_tag f);
  eac_claim_tree : forall f,
    eap_pattern_tree (fun i => enc (f i)) (fun _ => 0%nat) eac_claim_pattern = enc_formula (eac_claim f);
  eac_tag_slots : forall f, eac_tag (fun i => f (eap_slot eac_count i)) = eac_tag f;
  eac_claim_slots : forall f, eac_claim (fun i => f (eap_slot eac_count i)) = eac_claim f;
  eac_accepted : forall f, (forall i, wf (f i) = true) ->
    axiom_formula THFinite (eac_tag f) = Some (eac_claim f);
  eac_field_bound : forall f i, (i < eac_count)%nat ->
    word_code (tree_bits (enc (f i))) <= word_code (tree_bits (enc_axiom (eac_tag f)))
}.

Definition eap_context_matrix {X enc wf} (ctx : @eap_axiom_context X enc wf) G tag claim :=
  And (eap_fields_formula (eac_count ctx) G)
    (And
      (eap_pattern_formula (eac_tag_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i))
        (fun _ => zero) (eph_lift (eac_count ctx) tag))
      (eap_pattern_formula (eac_claim_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i))
        (fun _ => zero) (eph_lift (eac_count ctx) claim))).
Definition eap_context_formula {X enc wf} (ctx : @eap_axiom_context X enc wf) G tag claim :=
  eph_exists (eac_count ctx) (add tag claim) (eap_context_matrix ctx G tag claim).

Lemma eap_context_matrix_bounded X enc wf (ctx : @eap_axiom_context X enc wf) G tag claim :
  (forall t, bounded (G t)) -> bounded (eap_context_matrix ctx G tag claim).
Proof.
  intro H. apply arithmetic_bounded_and; [apply eap_fields_bounded, H |].
  apply arithmetic_bounded_and; apply eap_pattern_bounded.
Qed.
Lemma eap_context_bounded X enc wf (ctx : @eap_axiom_context X enc wf) G tag claim :
  (forall t, bounded (G t)) -> bounded (eap_context_formula ctx G tag claim).
Proof. intro H. apply eph_exists_bounded, eap_context_matrix_bounded, H. Qed.
Lemma eap_context_language X enc wf (ctx : @eap_axiom_context X enc wf) G tag claim :
  (forall t, term_wf TEA t = true -> formula_wf TEA (G t) = true) ->
  term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_context_formula ctx G tag claim) = true.
Proof.
  intros HG Htag Hclaim. apply eph_exists_language.
  - unfold add; cbn. now rewrite Htag, Hclaim.
  - unfold eap_context_matrix, And; cbn [formula_wf].
    rewrite eap_fields_language by exact HG.
    rewrite !eap_pattern_language; try reflexivity; rewrite ?eph_lift_language; auto.
Qed.

Theorem eap_context_correct X enc wf (default : X) (ctx : @eap_axiom_context X enc wf) G rho tag claim :
  (forall t, bounded (G t)) ->
  (forall rho t, formula_denote rho (G t) <->
    exists x, wf x = true /\ term_denote rho t = word_code (tree_bits (enc x))) ->
  (formula_denote rho (eap_context_formula ctx G tag claim) <->
   exists f, (forall i, wf (f i) = true) /\
     term_denote rho tag = word_code (tree_bits (enc_axiom (eac_tag ctx f))) /\
     term_denote rho claim = word_code (tree_bits (enc_formula (eac_claim ctx f)))).
Proof.
  intros HB HG. unfold eap_context_formula. rewrite eap_exists_block by
    (apply eap_context_matrix_bounded, HB).
  unfold eap_context_matrix. split.
  - intros (values & Hbound & Hbody).
    rewrite conjunction_denote in Hbody by (apply bounded_formula_denote_dec;
      first [apply eap_fields_bounded, HB | apply arithmetic_bounded_and; apply eap_pattern_bounded]).
    destruct Hbody as [Hfields Hbody].
    rewrite (@eap_fields_denote _ _ G (fun c => exists x, wf x = true /\ c = word_code (tree_bits (enc x))) HB HG) in Hfields.
    assert (Hchoose : forall i, (i < eac_count ctx)%nat ->
      exists x, wf x = true /\ values i = word_code (tree_bits (enc x))).
    { intros i Hi. specialize (Hfields i Hi). rewrite eap_block_local in Hfields by exact Hi. exact Hfields. }
    destruct (@eap_finite_choices X default (eac_count ctx)
      (fun i x => wf x = true /\ values i = word_code (tree_bits (enc x))) Hchoose) as [f Hf].
    set (f' := fun i => f (eap_slot (eac_count ctx) i)).
    assert (Hwf : forall i, wf (f' i) = true).
    { intro i. apply (proj1 (Hf _ (eap_slot_bound i (eac_count_positive ctx)))). }
    assert (Hcodes : forall i, term_denote (eap_block_env (eac_count ctx) values rho)
      (Var (eap_slot (eac_count ctx) i)) = word_code (tree_bits (enc (f' i)))).
    { intro i. cbn [term_denote]. rewrite eap_block_local by apply eap_slot_bound, eac_count_positive.
      exact (proj2 (Hf _ (eap_slot_bound i (eac_count_positive ctx)))). }
    rewrite conjunction_denote in Hbody by (apply bounded_formula_denote_dec, eap_pattern_bounded).
    destruct Hbody as [Htag Hclaim].
    apply (proj1 (@eap_pattern_correct _ (eac_tag_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero)
      (fun i => enc (f' i)) (fun _ => 0%nat) _ Hcodes ltac:(reflexivity))) in Htag.
    apply (proj1 (@eap_pattern_correct _ (eac_claim_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero)
      (fun i => enc (f' i)) (fun _ => 0%nat) _ Hcodes ltac:(reflexivity))) in Hclaim.
    rewrite eap_block_lift, eac_tag_tree in Htag.
    rewrite eap_block_lift, eac_claim_tree in Hclaim.
    exists f'. auto.
  - intros (f & Hwf & Htag & Hclaim).
    set (values := fun i => word_code (tree_bits (enc (f i)))).
    exists values. split.
    + intros i Hi. cbn [term_denote add arithmetic_fn2]. unfold values.
      pose proof (@eac_field_bound X enc wf ctx f i Hi). rewrite <- Htag in H. lia.
    + rewrite conjunction_denote by (apply bounded_formula_denote_dec;
        first [apply eap_fields_bounded, HB | apply arithmetic_bounded_and; apply eap_pattern_bounded]). split.
      * rewrite (@eap_fields_denote _ _ G (fun c => exists x, wf x = true /\ c = word_code (tree_bits (enc x))) HB HG). intros i Hi.
        cbn [term_denote]. rewrite eap_block_local by exact Hi. exists (f i). auto.
      * rewrite conjunction_denote by (apply bounded_formula_denote_dec, eap_pattern_bounded).
        assert (Hcodes : forall i, term_denote (eap_block_env (eac_count ctx) values rho)
          (Var (eap_slot (eac_count ctx) i)) =
          word_code (tree_bits (enc (f (eap_slot (eac_count ctx) i))))).
        { intro i. cbn [term_denote]. rewrite eap_block_local by apply eap_slot_bound, eac_count_positive.
          reflexivity. }
        split.
        -- apply (proj2 (@eap_pattern_correct _ (eac_tag_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero)
             (fun i => enc (f (eap_slot (eac_count ctx) i))) (fun _ => 0%nat) _ Hcodes ltac:(reflexivity))).
           rewrite eap_block_lift, eac_tag_tree, eac_tag_slots. exact Htag.
        -- apply (proj2 (@eap_pattern_correct _ (eac_claim_pattern ctx) (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero)
             (fun i => enc (f (eap_slot (eac_count ctx) i))) (fun _ => 0%nat) _ Hcodes ltac:(reflexivity))).
           rewrite eap_block_lift, eac_claim_tree, eac_claim_slots. exact Hclaim.
Qed.

Theorem eap_context_accepted X enc wf (default : X) (ctx : @eap_axiom_context X enc wf) G rho tag claim :
  (forall t, bounded (G t)) ->
  (forall rho t, formula_denote rho (G t) <->
    exists x, wf x = true /\ term_denote rho t = word_code (tree_bits (enc x))) ->
  formula_denote rho (eap_context_formula ctx G tag claim) ->
  exists a p, term_denote rho tag = word_code (tree_bits (enc_axiom a)) /\
    term_denote rho claim = word_code (tree_bits (enc_formula p)) /\
    axiom_formula THFinite a = Some p.
Proof.
  intros HB HG H. apply (@eap_context_correct X enc wf default ctx G rho tag claim HB HG) in H
    as (f & Hwf & Htag & Hclaim).
  exists (eac_tag ctx f), (eac_claim ctx f). repeat split; try assumption. now apply eac_accepted.
Qed.

Print Assumptions eap_context_correct.
Print Assumptions eap_context_accepted.
