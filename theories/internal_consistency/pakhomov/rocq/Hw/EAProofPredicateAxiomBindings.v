(** A finite binder block exposes its numerical fields without imposing
    any scope condition on the object-language syntax stored in them. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs ArithmeticSemantics
  EAProofPredicateHilbertBindings.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_block_env k (values : nat -> N) (rho : valuation) : valuation :=
  fun i => if Nat.ltb i k then values i else rho (i-k)%nat.

Lemma eap_block_local k values rho i : (i < k)%nat -> eap_block_env k values rho i = values i.
Proof. intro H. unfold eap_block_env. now rewrite (proj2 (Nat.ltb_lt i k) H). Qed.
Lemma eap_block_outer k values rho i : eap_block_env k values rho (k+i)%nat = rho i.
Proof.
  unfold eap_block_env. rewrite (proj2 (Nat.ltb_ge (k+i) k) ltac:(lia)).
  f_equal. lia.
Qed.
Lemma eap_block_extension k values values' rho x :
  (forall i, (i < k)%nat -> values' i = values i) -> values' k = x ->
  forall i, eap_block_env k values (extend_valuation x rho) i =
    eap_block_env (S k) values' rho i.
Proof.
  intros Hlocal Hlast i. destruct (Nat.lt_trichotomy i k) as [Hlt | [Heq | Hgt]].
  - rewrite !eap_block_local by lia. symmetry. now apply Hlocal.
  - subst i. unfold eap_block_env. rewrite Nat.ltb_irrefl, Nat.sub_diag.
    rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)). cbn [extend_valuation]. symmetry. exact Hlast.
  - unfold eap_block_env. rewrite (proj2 (Nat.ltb_ge i k) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_ge i (S k)) ltac:(lia)).
    replace (i-k)%nat with (S (i-S k)) by lia. reflexivity.
Qed.

Theorem eap_witnesses_block k cap rho p :
  eph_witnesses k cap rho p <->
  exists values, (forall i, (i < k)%nat -> values i <= cap) /\
    formula_denote (eap_block_env k values rho) p.
Proof.
  revert rho. induction k as [|k IH]; intro rho; cbn [eph_witnesses].
  - split.
    + intro H. exists (fun _ => 0). split; [intros; lia |].
      eapply (proj2 (@formula_denote_ext (eap_block_env 0 (fun _ => 0) rho) rho p
        ltac:(intro i; unfold eap_block_env; cbn; now rewrite Nat.sub_0_r))). exact H.
    + intros (values & Hbound & H). eapply (proj1 (@formula_denote_ext
        (eap_block_env 0 values rho) rho p
        ltac:(intro i; unfold eap_block_env; cbn; now rewrite Nat.sub_0_r))). exact H.
  - split.
    + intros (x & Hx & H). apply IH in H as (values & Hbound & Hbody).
      set (values' := fun i => if Nat.ltb i k then values i else x).
      exists values'. split.
      * intros i Hi. unfold values'. destruct (Nat.ltb i k) eqn:E.
        -- apply Hbound. now apply Nat.ltb_lt in E.
        -- exact Hx.
      * eapply (proj1 (@formula_denote_ext _ _ p
          (@eap_block_extension k values values' rho x
            ltac:(intros i Hi; unfold values'; now rewrite (proj2 (Nat.ltb_lt i k) Hi))
            ltac:(unfold values'; now rewrite Nat.ltb_irrefl)))). exact Hbody.
    + intros (values & Hbound & Hbody). exists (values k). split; [apply Hbound; lia |].
      apply IH. exists values. split; [intros; apply Hbound; lia |].
      eapply (proj2 (@formula_denote_ext _ _ p
        (@eap_block_extension k values values rho (values k) ltac:(auto) eq_refl))). exact Hbody.
Qed.

Theorem eap_exists_block k rho cap p : bounded p ->
  (formula_denote rho (eph_exists k cap p) <->
   exists values, (forall i, (i < k)%nat -> values i <= term_denote rho cap) /\
     formula_denote (eap_block_env k values rho) p).
Proof. intro H. rewrite eph_exists_denote by exact H. apply eap_witnesses_block. Qed.

Lemma eap_lift_denote rho k t :
  term_denote rho (eph_lift k t) = term_denote (fun i => rho (k+i)%nat) t.
Proof.
  revert rho. induction k as [|k IH]; intro rho; cbn [eph_lift]; [reflexivity |].
  rewrite term_denote_ren, IH. reflexivity.
Qed.
Lemma eap_block_lift rho k values t :
  term_denote (eap_block_env k values rho) (eph_lift k t) = term_denote rho t.
Proof. rewrite eap_lift_denote. apply term_denote_ext. apply eap_block_outer. Qed.

Print Assumptions eap_exists_block.
Print Assumptions eap_block_lift.
