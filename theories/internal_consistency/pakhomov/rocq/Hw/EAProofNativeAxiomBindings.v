(** Choice-free native values for the fixed finite binder blocks in axiom
    schemas.  The number of binders is standard; their values need not be. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EAProofPredicateHilbertBindings
  EAProofNativeHilbertBindings EAProofPredicateAxiomContexts.
Unset Implicit Arguments.

Definition ehn_block_env M k (values rho : er_valuation M) : er_valuation M :=
  fun i => if Nat.ltb i k then values i else rho (i-k).
Lemma ehn_block_local M k values rho i : i < k -> ehn_block_env M k values rho i = values i.
Proof. intro H. unfold ehn_block_env. now rewrite (proj2 (Nat.ltb_lt i k) H). Qed.
Lemma ehn_block_outer M k values rho i : ehn_block_env M k values rho (k+i) = rho i.
Proof.
  unfold ehn_block_env. rewrite (proj2 (Nat.ltb_ge (k+i) k) ltac:(lia)). f_equal. lia.
Qed.
Lemma ehn_block_extension M k values values' rho x :
  (forall i, i < k -> values' i = values i) -> values' k = x ->
  forall i, ehn_block_env M k values (er_extend M x rho) i = ehn_block_env M (S k) values' rho i.
Proof.
  intros Hlocal Hlast i. destruct (Nat.lt_trichotomy i k) as [Hlt|[E|Hgt]].
  - rewrite !ehn_block_local by lia. symmetry. now apply Hlocal.
  - subst i. unfold ehn_block_env. rewrite Nat.ltb_irrefl, Nat.sub_diag.
    rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)). cbn [er_extend]. symmetry. exact Hlast.
  - unfold ehn_block_env. rewrite (proj2 (Nat.ltb_ge i k) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_ge i (S k)) ltac:(lia)). replace (i-k) with (S (i-S k)) by lia. reflexivity.
Qed.

Section Bindings.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ehn_formula_ext rho tau p : (forall i, rho i = tau i) ->
  (er_formula_denote M rho p <-> er_formula_denote M tau p).
Proof. intro H. apply er_formula_valuation_proper; [exact A|]. intro i. rewrite H. apply er_eq_refl, A. Qed.

Theorem ehn_witnesses_block k cap rho p : ehn_witnesses M k cap rho p <->
  exists values, (forall i, i < k -> er_order M (values i) cap) /\
    er_formula_denote M (ehn_block_env M k values rho) p.
Proof.
  revert rho. induction k as [|k IH]; intro rho; cbn [ehn_witnesses].
  - split.
    + intro H. exists (fun _ => er_default M). split; [intros; lia|].
      apply (proj2 (ehn_formula_ext (ehn_block_env M 0 (fun _ => er_default M) rho) rho p
        ltac:(intro i; unfold ehn_block_env; cbn; now rewrite Nat.sub_0_r))). exact H.
    + intros [values [_ H]]. apply (proj1 (ehn_formula_ext (ehn_block_env M 0 values rho) rho p
        ltac:(intro i; unfold ehn_block_env; cbn; now rewrite Nat.sub_0_r))). exact H.
  - split.
    + intros [x [Hx H]]. apply IH in H as [values [Hbound Hbody]].
      set (values' := fun i => if Nat.ltb i k then values i else x). exists values'. split.
      * intros i Hi. unfold values'. destruct (Nat.ltb i k) eqn:E; [apply Hbound; now apply Nat.ltb_lt in E|exact Hx].
      * apply (proj1 (ehn_formula_ext _ _ p (ehn_block_extension M k values values' rho x
          ltac:(intros i Hi; unfold values'; now rewrite (proj2 (Nat.ltb_lt i k) Hi))
          ltac:(unfold values'; now rewrite Nat.ltb_irrefl)))). exact Hbody.
    + intros [values [Hbound Hbody]]. exists (values k). split; [apply Hbound; lia|].
      apply IH. exists values. split; [intros; apply Hbound; lia|].
      apply (proj2 (ehn_formula_ext _ _ p (ehn_block_extension M k values values rho (values k)
        ltac:(auto) eq_refl))). exact Hbody.
Qed.

Theorem ehn_exists_block k rho cap b p : er_term_denote M rho cap b ->
  (er_formula_denote M rho (eph_exists k cap p) <->
   exists values, (forall i, i < k -> er_order M (values i) b) /\
     er_formula_denote M (ehn_block_env M k values rho) p).
Proof. intro H. rewrite (ehn_exists_denote M classic A k rho cap b p H). apply ehn_witnesses_block. Qed.

Lemma ehn_lift_denote rho k t v : er_term_denote M rho (eph_lift k t) v <->
  er_term_denote M (fun i => rho (k+i)) t v.
Proof.
  revert rho. induction k as [|k IH]; intro rho; cbn [eph_lift]; [reflexivity|].
  rewrite er_term_denote_ren, IH. reflexivity.
Qed.
Theorem ehn_block_lift rho k values t v :
  er_term_denote M (ehn_block_env M k values rho) (eph_lift k t) v <-> er_term_denote M rho t v.
Proof.
  rewrite ehn_lift_denote. apply er_term_valuation_proper; [exact A|].
  intro i. rewrite ehn_block_outer. apply er_eq_refl, A.
Qed.

Theorem ehn_fields_denote rho k G (P : er_carrier M -> Prop) :
  (forall tau t v, er_term_denote M tau t v -> (er_formula_denote M tau (G t) <-> P v)) ->
  (er_formula_denote M rho (eap_fields_formula k G) <-> forall i, i < k -> P (rho i)).
Proof.
  intro HG. induction k as [|k IH]; cbn [eap_fields_formula].
  - split; [intros; lia|]. intros _. apply er_eq_reflexive, A.
  - rewrite (er_and_denote M classic), (HG rho (Var k) (rho k) (er_var_eval M A rho k)), IH.
    split.
    + intros [Hk Hi] i Hlt. destruct (Nat.eq_dec i k); [now subst|apply Hi; lia].
    + intro H. split; [apply H; lia|intros i Hi; apply H; lia].
Qed.

End Bindings.
Print Assumptions ehn_exists_block.
Print Assumptions ehn_block_lift.
Print Assumptions ehn_fields_denote.
