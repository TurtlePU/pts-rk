(** Compact bounded blocks for the finite proof-checking diagrams. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs ArithmeticSemantics TraceFormulas.
Unset Implicit Arguments.
Open Scope N_scope.

Fixpoint eph_lift k t := match k with O => t | S j => ren_term S (eph_lift j t) end.
Fixpoint eph_exists k cap p := match k with
  | O => p
  | S j => bounded_exists cap (eph_exists j (ren_term S cap) p)
  end.
Fixpoint eph_witnesses k (cap : N) rho p : Prop := match k with
  | O => formula_denote rho p
  | S j => exists x, x <= cap /\ eph_witnesses j cap (extend_valuation x rho) p
  end.

Lemma eph_exists_bounded k cap p : bounded p -> bounded (eph_exists k cap p).
Proof. revert cap. induction k; intros cap Hp; [exact Hp|].
  apply bounded_exists_bounded, IHk, Hp. Qed.
Lemma eph_exists_language k cap p : term_wf TEA cap = true -> formula_wf TEA p = true ->
  formula_wf TEA (eph_exists k cap p) = true.
Proof. revert cap. induction k; intros cap Hcap Hp; [exact Hp|].
  apply bounded_exists_language; [exact Hcap|]. apply IHk; [now rewrite term_wf_ren|exact Hp]. Qed.
Lemma eph_lift_language k t : term_wf TEA (eph_lift k t) = term_wf TEA t.
Proof. induction k; cbn [eph_lift]; [reflexivity|now rewrite term_wf_ren]. Qed.

Theorem eph_exists_denote k rho cap p : bounded p ->
  (formula_denote rho (eph_exists k cap p) <-> eph_witnesses k (term_denote rho cap) rho p).
Proof.
  revert rho cap. induction k; intros rho cap Hp; [reflexivity|]. cbn [eph_exists eph_witnesses].
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, eph_exists_bounded, Hp).
  setoid_rewrite (fun x => IHk (extend_valuation x rho) (ren_term S cap) Hp).
  setoid_rewrite term_denote_lift. reflexivity.
Qed.

Lemma eph_exists_scoped k n cap p : scoped_term n cap = true -> scoped (n+k) p = true ->
  scoped n (eph_exists k cap p) = true.
Proof.
  revert n cap. induction k; intros n cap Hcap Hp; cbn [eph_exists].
  - now rewrite Nat.add_0_r in Hp.
  - apply bounded_exists_scoped; [exact Hcap|]. apply (IHk (S n)).
    + now rewrite arithmetic_scoped_lift.
    + replace (S n+k)%nat with (n+S k)%nat by lia. exact Hp.
Qed.

Print Assumptions eph_exists_denote.
Print Assumptions eph_exists_scoped.
