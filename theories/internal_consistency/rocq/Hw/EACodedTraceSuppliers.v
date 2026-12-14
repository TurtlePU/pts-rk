(** Native proofs of the three exact coding facts needed by conservation.
    The quantified structures are arbitrary models of the original EA
    theory. The recoder and field bound use explicitly checked Delta0
    induction predicates; no generated MM0 proof module is imported. *)
From Hw Require Import EACodedTraceLaws EANativeTower EANativeTowerDownward.
Unset Implicit Arguments.

Theorem eac_actual_coded_trace_laws (classic : forall P : Prop, ~~P -> P) :
  eac_coded_trace_laws.
Proof.
  constructor; intros M HM rho.
  - exact (ent_tower_zero_valid M classic HM rho).
  - exact (ent_tower_successor_valid M classic HM rho).
  - exact (ent_superexp_downward_valid M classic HM rho).
Qed.

Print Assumptions eac_actual_coded_trace_laws.
