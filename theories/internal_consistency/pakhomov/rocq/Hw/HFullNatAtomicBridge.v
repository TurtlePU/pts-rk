(** Transport of the common SUM atomic theorem to the literal H formulas.
    Subtype valuations use the naturalness proofs of the given pair sums. *)
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HFullNatStructure HFullNatRelationalSemantics HSmallDomain HFiniteMarginSemantics
  HSumTransfer EARelationalSemantics SumInterpretation SumRelationalSemantics
  SumRelationalPairs SumRelationalTransfer.
Unset Implicit Arguments.
Local Opaque hs_formula_denote.

Theorem hfs_atomic_bridge M (classic : h_classical) (HM : hs_model M)
    (atoms : forall anchor Hanchor,
      sum_rel_atomic_contract (hfs_natural_structure M anchor Hanchor)
        (fun _ => True) (fun _ => True)) :
  hst_natural_atomic_agreement M.
Proof.
  intros p rho tau Hatom Hw Hpair.
  pose proof (hst_pair_domain M (hss_nat M) rho tau Hpair) as Htau.
  pose proof (hst_pair_source_natural M classic HM (hss_nat M) rho tau Hpair) as Hrho.
  pose (E := hfs_natural_structure M (tau 0) (Htau 0)).
  pose (rho' := (fun i => exist _ (rho i) (Hrho i)) : er_valuation E).
  pose (tau' := (fun i => exist _ (tau i) (Htau i)) : er_valuation E).
  assert (Hpairs : sum_rel_pair_valuation E (fun _ => True) rho' tau').
  { intro i. split; [exact I|]. split; [exact I|]. exact (proj2 (proj2 (Hpair i))). }
  pose proof (atoms (tau 0) (Htau 0) p rho' tau' Hatom Hw Hpairs) as Hrel.
  pose proof (hfs_relational_denote M classic (tau 0) (Htau 0) p Hw rho' rho
    ltac:(intro i; reflexivity)) as Hsource.
  assert (Hsumwf : formula_wf TPred (sum_matrix p) = true).
  { exact (proj1 (proj1 (delta0b_correct TPred (sum_matrix p)) (sum_matrix_delta0 p))). }
  pose proof (hfs_relational_denote M classic (tau 0) (Htau 0) (sum_matrix p) Hsumwf tau' tau
    ltac:(intro i; reflexivity)) as Htarget.
  unfold E in Hrel. tauto.
Qed.

Print Assumptions hfs_atomic_bridge.
