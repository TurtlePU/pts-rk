(** Widths of the three shared site tables at the start of a comparison. *)
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptHeightEquality Require Resources.
From ManuscriptUntaggedEquality Require Occurrence ProductSites StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From Stdlib Require Import Lia.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma at_slot G e tags h k z parent (win:CaseContext.window G e tags h k z parent):
 (derives G(ProductSites.ready(Occurrence.sites e)) *
 (derives G(Le(e 3)z) * (derives G(Le(e 4)z) * derives G(Le(e 5)z))))%type.
Proof.
 pose(F:=Resources.fixed _ _ (CaseContext.models _ _ _ _ _ _ _ win)).
 pose(base:=CaseContext.baseline _ _ _ _ _ _ _ win).
 pose(bounds:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F)))).
 exact(and_left _ _ _ F,(transitive _ _ _ _ (and_left _ _ _ bounds)base,
  (transitive _ _ _ _ (and_left _ _ _(and_right _ _ _ bounds))base,
   transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ bounds))base))).
Qed.
Lemma storage G z parent (pay:derives G(Le(it 16384 z)parent)):
 derives G(Le(it StagePrices.storage z)parent).
Proof. eapply transitive;[|exact pay]. apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
