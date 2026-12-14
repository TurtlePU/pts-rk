(** Arbitrary-cutoff histories for source subterms and for classifiers
    exposed by the original typing rules. The same pass observer and
    the same pair of tower digits suffice for all depths. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticSourceStageSelection
 ArithmeticProjectedRawInput ArithmeticProjectedSweepTerms ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticBoundedDigitSubstitution
 ArithmeticParallelRoundResources ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticNormalHistorySyntax.
Module ArithmeticProjectedNestedHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Abbreviation result:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation end_at:=ArithmeticProjectedSweepWindow.end_at.
Local Abbreviation start_at:=ArithmeticProjectedSweepWindow.start_at.
Local Abbreviation start_value:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation final:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation base:=ArithmeticProjectedSweepWindow.source.
Definition value_up G B n k x t y J f (m:ext G J f) (v:value G B n k x t y):value J (rn f B)(rn f n)(rn f k)(rn f x)(rn f t)(rn f y).
Proof.
 destruct v as [R M H S0 Y];refine (ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ (rn f R) _ _ (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m S0) _).
 - pose proof (m _ M) as a;rewrite model_rename,ArithmeticTermTowerBounds.iterate_rename in a;exact a.
 - pose proof (m _ H) as a;rewrite fact_rename in a;change (derives J (fact (rn f R) (Succ (rn f (it 153 B))) Substitute [rn f k;rn f x;rn f t;rn f y])) in a;rewrite ArithmeticTermTowerBounds.iterate_rename in a;exact a.
 - pose proof (m _ Y) as a;cbn [rename_formula] in a;rewrite ArithmeticTermTowerBounds.iterate_rename in a;exact a.
Qed.
Theorem run G e mid r v p n k x t X (W:paid G e mid r v) (P:derives G (ready (final v) p))
 (A:scoped G n x) (F:scoped G (Succ n) t) (K:derives G (Le k n)) (N:derives G (Le n (base mid)))
 (T:derives G (Le t (base mid))) (U:derives G (Le x (it 21 (base mid))))
 (go:forall J f y u H,ext G J f->value J (rn f (it 21 (base mid)))(rn f n)(rn f k)(rn f x)(rn f t) y->
 derives J (result (rn f (final v))(act f p)(rn f n) y (rn f r) u H)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProjectedRawInput.observe G (it 21 (base mid)) n k x t);[exact A|exact F|exact K|
 eapply transitive;[exact N|apply ArithmeticTermTowerBounds.increasing]|exact U|eapply transitive;[exact T|apply ArithmeticTermTowerBounds.increasing]|].
 intros J f y m raw;pose proof (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw) as bound0.
 assert (cost:derives J (Le (Add (rn f n) y)(rn f (start_value mid)))).
 { unfold start_value,base,ArithmeticProjectedSweepWindow.source in *;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in bound0|-*.
   pose proof (m _ N) as nn;cbn [rename_formula] in nn;rewrite ArithmeticTermTowerBounds.iterate_rename in nn.
   apply (ArithmeticTermTowerBounds.sum_bound _ _ _ (it 174 (it 256 (rn f (digit mid)))));[eapply transitive;[exact nn|apply ArithmeticTermTowerBounds.increasing]|exact bound0]. }
 destruct W as [sg upper start last room sw].
 eapply (ArithmeticProjectedSweepTerms.within J (rn f (e 4))(rn f (e 3))(rn f (e 5))(rn f (e 6))(act f p)(rn f (start_at mid))(rn f (start_value mid))(rn f n) y (rn f r)(rn f (end_at mid r))(rn f (final v))).
 - pose proof (m _ P) as z;rewrite ArithmeticParallelPassBounds.ready_rename in z;exact z.
 - change (derives G (ArithmeticTowerSyntax.segment (e 3)(e 4)(e 5)(e 6))) in sg;pose proof (m _ sg) as z;rewrite ArithmeticTowerRowSyntax.segment_rename in z;exact z.
 - pose proof (m _ start) as z;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in z;exact z.
 - pose proof (m _ last) as z;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in z;exact z.
 - pose proof (m _ room) as z;cbn [rename_formula] in z;rewrite ArithmeticProjectedSweepTerms.last_ren in z;exact z.
 - exact (m _ upper).
 - exact cost.
 - exact (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw).
 - intros L g u H mv rr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof (value_up _ _ _ _ _ _ _ _ _ mv raw) as vr;repeat rewrite ArithmeticEquality.rename_term_comp in vr.
   eapply (go _ (fun i=>g(f i)) (rn g y) u H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv));[exact vr|].
   eapply (eq_rect _ (derives L) rr);unfold result,act;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
End ArithmeticProjectedNestedHistories.
Print Assumptions ArithmeticProjectedNestedHistories.run.
