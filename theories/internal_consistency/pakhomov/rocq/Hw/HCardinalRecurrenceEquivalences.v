(** Zero and successor equivalences in the actual core-cardinal algebra. *)
From Hw Require Import HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidCardinalSets HSetoidCardinalOperations EARelationalSemantics
  EARelationalRecurrences HCardinalTermEvaluation HCardinalRelationalAlgebra HCardinalRelationalBase.
Unset Implicit Arguments.

Theorem hcf_add_zero_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 a z c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Ha : hss_rank_core M a) (Hz : hss_rank_core M z) (Hc : hss_rank_core M c) :
  hss_empty M z -> (hcs_addition M tag0 tag1 a z c <-> hcs_equinumerous M c a).
Proof.
  exact (er_add_zero_iff (hce_cardinal_structure M tag0 tag1 a Ha)
    (hce_cardinal_algebra M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (exist _ a Ha) (exist _ z Hz) (exist _ c Hc)).
Qed.

Theorem hcf_add_successor_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 a n b q c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Ha : hss_rank_core M a) (Hn : hss_rank_core M n) (Hb : hss_rank_core M b)
  (Hq : hss_rank_core M q) (Hc : hss_rank_core M c) :
  hcs_successor M n b -> hcs_addition M tag0 tag1 a n q ->
  (hcs_addition M tag0 tag1 a b c <-> hcs_successor M q c).
Proof.
  exact (er_add_successor_iff (hce_cardinal_structure M tag0 tag1 a Ha)
    (hce_cardinal_algebra M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (exist _ a Ha) (exist _ n Hn) (exist _ b Hb) (exist _ q Hq) (exist _ c Hc)).
Qed.

Theorem hcf_mul_zero_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 a z c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Ha : hss_rank_core M a) (Hz : hss_rank_core M z) (Hc : hss_rank_core M c) :
  hss_empty M z -> (hcs_multiplication M a z c <-> hss_empty M c).
Proof.
  exact (er_mul_zero_iff (hce_cardinal_structure M tag0 tag1 a Ha)
    (hce_cardinal_algebra M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (exist _ a Ha) (exist _ z Hz) (exist _ c Hc)).
Qed.

Theorem hcf_mul_successor_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 a n b q c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Ha : hss_rank_core M a) (Hn : hss_rank_core M n) (Hb : hss_rank_core M b)
  (Hq : hss_rank_core M q) (Hc : hss_rank_core M c) :
  hcs_successor M n b -> hcs_multiplication M a n q ->
  (hcs_multiplication M a b c <-> hcs_addition M tag0 tag1 q a c).
Proof.
  exact (er_mul_successor_iff (hce_cardinal_structure M tag0 tag1 a Ha)
    (hce_cardinal_algebra M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 a Ha Ht0 Ht1 Hneq)
    (exist _ a Ha) (exist _ n Hn) (exist _ b Hb) (exist _ q Hq) (exist _ c Hc)).
Qed.

Theorem hcf_exp_zero_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 z c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Hz : hss_rank_core M z) (Hc : hss_rank_core M c) :
  hss_empty M z -> (hcs_exponent M z c <-> hcs_successor M z c).
Proof.
  exact (er_exp_zero_iff (hce_cardinal_structure M tag0 tag1 z Hz)
    (hce_cardinal_algebra M classic HM tag0 tag1 z Hz Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 z Hz Ht0 Ht1 Hneq)
    (exist _ z Hz) (exist _ c Hc)).
Qed.

Theorem hcf_exp_successor_iff M (classic : h_classical) (HM : hs_model M) tag0 tag1 n b q c
  (Ht0 : hss_rank_core M tag0) (Ht1 : hss_rank_core M tag1) (Hneq : ~ hs_equality M tag0 tag1)
  (Hn : hss_rank_core M n) (Hb : hss_rank_core M b) (Hq : hss_rank_core M q) (Hc : hss_rank_core M c) :
  hcs_successor M n b -> hcs_exponent M n q ->
  (hcs_exponent M b c <-> hcs_addition M tag0 tag1 q q c).
Proof.
  exact (er_exp_successor_iff (hce_cardinal_structure M tag0 tag1 n Hn)
    (hce_cardinal_algebra M classic HM tag0 tag1 n Hn Ht0 Ht1 Hneq)
    (hce_cardinal_base_laws M classic HM tag0 tag1 n Hn Ht0 Ht1 Hneq)
    (exist _ n Hn) (exist _ b Hb) (exist _ q Hq) (exist _ c Hc)).
Qed.

Print Assumptions hcf_add_successor_iff.
Print Assumptions hcf_mul_successor_iff.
Print Assumptions hcf_exp_successor_iff.
