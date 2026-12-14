(** The seven full-NAT arithmetic laws are proved by native Rocq mathematics
    for the exact original graph definitions.  No incoming MM0 proof is used. *)
From Hw Require Import HSetSemantics HFullNatGraphLaws HNativeFullNat
  HNativeFullNatMultiplication HNativeFullNatExponentiation.
Unset Implicit Arguments.

Theorem hn_full_nat_add_laws (classic : h_classical) : hfg_add_laws.
Proof.
  constructor; intros M HM.
  - exact (hnf_add_zero M classic HM).
  - exact (hnf_add_successor M classic HM).
  - exact (hnf_add_bounds M classic HM).
Qed.

Theorem hn_full_nat_mul_laws (classic : h_classical) : hfg_mul_laws.
Proof.
  constructor; intros M HM.
  - exact (hnf_mul_zero M classic HM).
  - exact (hnf_mul_successor M classic HM).
Qed.

Theorem hn_full_nat_exp_laws (classic : h_classical) : hfg_exp_laws.
Proof.
  constructor; intros M HM.
  - exact (hnf_exp_zero M classic HM).
  - exact (hnf_exp_successor M classic HM).
Qed.

Print Assumptions hn_full_nat_add_laws.
Print Assumptions hn_full_nat_mul_laws.
Print Assumptions hn_full_nat_exp_laws.
