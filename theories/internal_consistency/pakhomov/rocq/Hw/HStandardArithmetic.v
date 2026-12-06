(** Exact full-NAT arithmetic on externally indexed finite ordinals.
    The graph definitions are unchanged, including at a maximal natural.
    Every recurrence input below is an original-calculus proof certificate. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HStandardNumerals HFullNatGraphs HFullNatGraphLaws.
Unset Implicit Arguments.
Local Opaque hfg_add hfg_mul hfg_exp hfg_one.

Theorem hsa_add_numerals M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) i j a b c :
  hsn_numeral M i a -> hsn_numeral M j b ->
  (hfg_add M a b c <-> hsn_numeral M (i + j) c).
Proof.
  revert a b c. induction j; intros a b c Ha Hb.
  - rewrite (hfg_add_zero M classic cert HM a b c
      (hsn_numeral_natural M classic HM i a Ha) Hb), Nat.add_0_r.
    split.
    + intro Eca. exact (hsn_numeral_proper M classic HM i a c
        (hs_model_symmetric M HM c a Eca) Ha).
    + intro Hc. exact (hsn_numeral_unique M classic HM i c a Hc Ha).
  - destruct Hb as [d [Hd Hdb]].
    rewrite (hfg_add_successor M classic cert HM a d b c Hdb), Nat.add_succ_r.
    split.
    + intros [r [Har Hrc]]. exists r. split; [|exact Hrc].
      exact (proj1 (IHj a d r Ha Hd) Har).
    + intros [r [Hr Hrc]]. exists r. split; [|exact Hrc].
      exact (proj2 (IHj a d r Ha Hd) Hr).
Qed.

Theorem hsa_mul_numerals M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws) i j a b c :
  hsn_numeral M i a -> hsn_numeral M j b ->
  (hfg_mul M a b c <-> hsn_numeral M (i * j) c).
Proof.
  revert a b c. induction j; intros a b c Ha Hb.
  - rewrite (hfg_mul_zero M classic mulcert HM a b c
      (hsn_numeral_natural M classic HM i a Ha) Hb), Nat.mul_0_r. reflexivity.
  - destruct Hb as [d [Hd Hdb]].
    rewrite (hfg_mul_successor M classic mulcert HM a d b c Hdb), Nat.mul_succ_r.
    replace (i * j + i) with (i + i * j) by lia.
    split.
    + intros [r [Hmul Hadd]].
      pose proof (proj1 (IHj a d r Ha Hd) Hmul) as Hr.
      replace (i + i * j) with (i * j + i) by lia.
      exact (proj1 (hsa_add_numerals M classic HM addcert (i * j) i r a c Hr Ha) Hadd).
    + intro Hc.
      destruct (hsn_numeral_below_exists M classic HM (i + i * j) c Hc (i * j) ltac:(lia))
        as [r [Hr _]].
      exists r. split.
      * exact (proj2 (IHj a d r Ha Hd) Hr).
      * apply (proj2 (hsa_add_numerals M classic HM addcert (i * j) i r a c Hr Ha)).
        replace (i * j + i) with (i + i * j) by lia. exact Hc.
Qed.

Theorem hsa_exp_numerals M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (expcert : hfg_exp_laws) j b c :
  hsn_numeral M j b -> (hfg_exp M b c <-> hsn_numeral M (2 ^ j) c).
Proof.
  revert b c. induction j; intros b c Hb.
  - rewrite (hfg_exp_zero M classic expcert HM b c Hb), (hfg_one_adequate M classic c).
    reflexivity.
  - destruct Hb as [d [Hd Hdb]].
    rewrite (hfg_exp_successor M classic expcert HM d b c Hdb).
    replace (2 ^ S j) with (2 ^ j + 2 ^ j) by (rewrite Nat.pow_succ_r'; lia).
    split.
    + intros [r [Hexp Hadd]]. pose proof (proj1 (IHj d r Hd) Hexp) as Hr.
      exact (proj1 (hsa_add_numerals M classic HM addcert (2 ^ j) (2 ^ j) r r c Hr Hr) Hadd).
    + intro Hc.
      destruct (hsn_numeral_below_exists M classic HM (2 ^ j + 2 ^ j) c Hc (2 ^ j) ltac:(lia))
        as [r [Hr _]].
      exists r. split.
      * exact (proj2 (IHj d r Hd) Hr).
      * exact (proj2 (hsa_add_numerals M classic HM addcert (2 ^ j) (2 ^ j) r r c Hr Hr) Hc).
Qed.

Theorem hsa_add_values M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) i j k a b c :
  hsn_numeral M i a -> hsn_numeral M j b -> hsn_numeral M k c ->
  (hfg_add M a b c <-> i + j = k).
Proof.
  intros Ha Hb Hc. rewrite (hsa_add_numerals M classic HM cert i j a b c Ha Hb).
  split; [intro H; exact (hsn_numeral_index_unique M classic HM (i + j) k c H Hc)|].
  intros ->. exact Hc.
Qed.

Theorem hsa_mul_values M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws) i j k a b c :
  hsn_numeral M i a -> hsn_numeral M j b -> hsn_numeral M k c ->
  (hfg_mul M a b c <-> i * j = k).
Proof.
  intros Ha Hb Hc. rewrite (hsa_mul_numerals M classic HM addcert mulcert i j a b c Ha Hb).
  split; [intro H; exact (hsn_numeral_index_unique M classic HM (i * j) k c H Hc)|].
  intros ->. exact Hc.
Qed.

Theorem hsa_exp_values M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (expcert : hfg_exp_laws) i j a b :
  hsn_numeral M i a -> hsn_numeral M j b -> (hfg_exp M a b <-> 2 ^ i = j).
Proof.
  intros Ha Hb. rewrite (hsa_exp_numerals M classic HM addcert expcert i a b Ha).
  split; [intro H; exact (hsn_numeral_index_unique M classic HM (2 ^ i) j b H Hb)|].
  intros ->. exact Hb.
Qed.

Print Assumptions hsa_add_numerals.
Print Assumptions hsa_mul_numerals.
Print Assumptions hsa_exp_numerals.
Print Assumptions hsa_add_values.
Print Assumptions hsa_mul_values.
Print Assumptions hsa_exp_values.
