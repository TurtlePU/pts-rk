(** Remove the witnessed SUM margin in the literal H calculus. The same
    fixed additions serve both the large and the missing-numeral cases. *)
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics FullNATInterpretation SumInterpretation HFiniteMarginSemantics.
From Pi1Reification Require Levels Numerals.
From Pi1Limits Require ZeroMarginLaws ZeroMarginSmall ZeroMarginFinite
 RelativeHLogic RelativeRecovery RelativeCardProof RelativeSumLarge RelativeSumLocal ExplodingH.
Unset Implicit Arguments.
Section Removal.
Variable arithmetic:ZeroMarginLaws.certificate.
Variable sums:RelativeSumLocal.certificate.
Lemma open_law c:Provable TH(ZeroMarginLaws.law c).
Proof. apply RelativeCardProof.open_all,RelativeCardProof.open_all,RelativeCardProof.open_all,
 RelativeCardProof.open_all;exact(arithmetic c). Qed.
Variable n:nat.
Variable phi:formula.
Variable ok:pi1_pred_sentenceb phi=true.
Variable source:Provable TH(full_nat_translation n(sum_translation phi)).
Lemma large:ZeroMarginFinite.large n phi.
Proof.
 intros B M hm t nt v;exact(RelativeSumLarge.from_numeral B M hm sums
 (open_law ZeroMarginLaws.add0)(open_law ZeroMarginLaws.addS)n t nt phi ok source v).
Qed.
Theorem standard:Levels.truth phi.
Proof. exact(ZeroMarginFinite.standard arithmetic n phi ok large). Qed.
Theorem remove:Provable TH(full_nat_translation 0 phi).
Proof.
 destruct(Numerals.target_shape phi 0 ok)as[wf sc];apply(ExplodingH.completeness _ wf sc).
 intros B M hm v;apply RelativeHLogic.stable;intro deny.
 apply deny,(ZeroMarginSmall.from_truth B M hm (2*n) (fun u=>match u with ex_intro _ t nt=>deny(large B M hm t nt v)end) arithmetic phi ok standard v).
Qed.
End Removal.
Print Assumptions standard.
Print Assumptions remove.
