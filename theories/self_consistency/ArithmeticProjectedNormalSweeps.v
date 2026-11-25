(** The actual paid window acts on every normal source term in its original
    typing observer and every normal lifted replacement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedNestedHistories ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticBoundedDigitSubstitution
 ArithmeticTowerFixedIteration ArithmeticTypedSourceLocalSweeps ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticSourcePremiseInduction.
Module ArithmeticProjectedNormalSweeps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nrm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation ea:=ArithmeticSourcePremiseInduction.acted.
Lemma source_ren mid g:rn g (src mid)=src (moved g mid).
Proof. unfold src;apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma end_ren mid r g:rn g (ArithmeticProjectedSweepWindow.end_at mid r)=ArithmeticProjectedSweepWindow.end_at (moved g mid)(rn g r).
Proof. unfold ArithmeticProjectedSweepWindow.end_at,ArithmeticTypedSourceLocalSweeps.final;rewrite ArithmeticTowerFixedIteration.advance_rename,ArithmeticProjectedSweepTerms.last_ren,ArithmeticTowerFixedIteration.advance_rename;reflexivity. Qed.
Definition window_up G e mid r v J g (m:ext G J g) (W:paid G e mid r v):paid J (ea g e)(moved g mid)(rn g r)(rn g v).
Proof.
 destruct W as [tower cap first last rounds old];constructor.
 - pose proof (m _ tower) as H;rewrite supplied_rename in H;exact H.
 - pose proof (m _ cap) as H;cbn [rename_formula] in H;rewrite end_ren in H;exact H.
 - pose proof (m _ first) as H;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in H;unfold ArithmeticProjectedSweepWindow.start_at,ArithmeticProjectedSweepWindow.start_value in H;
   rewrite ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename in H;exact H.
 - pose proof (m _ last) as H;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,end_ren in H;unfold dst in H;rewrite ArithmeticTermTowerBounds.iterate_rename in H;exact H.
 - pose proof (m _ rounds) as H;cbn [rename_formula] in H;rewrite ArithmeticProjectedSweepTerms.last_ren,end_ren in H;unfold ArithmeticProjectedSweepWindow.start_at in H;rewrite ArithmeticTowerFixedIteration.advance_rename in H;exact H.
 - pose proof (m _ old) as H;cbn [rename_formula] in H;rewrite source_ren in H;change (derives J (Le (rn g (ArithmeticTypedModelSyntax.normal_limit (seed mid)))(src (moved g mid)))) in H;rewrite ArithmeticTypedModelSyntax.normal_limit_rename in H;exact H.
Qed.
Theorem normal G e mid r v p Y Q n k x t X (W:paid G e mid r v) (P:derives G (ready (dst v) p))
 (M:derives G (mods Y)) (V:derives G (mods Q)) (A:derives G (nrm Q n x)) (T:derives G (nrm Y (Succ n) t))
 (K:derives G (Le k n)) (N:derives G (Le n (src mid))) (B:derives G (Le t (src mid))) (U:derives G (Le x (it 21 (src mid))))
 (go:forall J f y u H,ext G J f->val J (rn f (it 21 (src mid)))(rn f n)(rn f k)(rn f x)(rn f t) y->
 derives J (trace (rn f (dst v))(act f p)(rn f n) y (rn f r) u H)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticProjectedNormalInputs.with_inputs;[exact M|exact V|exact T|exact A|].
 intros J f m sx st;pose proof (window_up _ _ _ _ _ _ _ m W) as ww.
 eapply (ArithmeticProjectedNestedHistories.run J (ea f e)(moved f mid)(rn f r)(rn f v)(act f p)(rn f n)(rn f k)(rn f x)(rn f t));
 [exact ww| |exact sx|exact st|exact (m _ K)| | | |].
 - pose proof (m _ P) as a;rewrite ArithmeticParallelPassBounds.ready_rename in a;unfold dst in a;rewrite ArithmeticTermTowerBounds.iterate_rename in a;exact a.
 - pose proof (m _ N) as a;cbn [rename_formula] in a;rewrite source_ren in a;exact a.
 - pose proof (m _ B) as a;cbn [rename_formula] in a;rewrite source_ren in a;exact a.
 - pose proof (m _ U) as a;cbn [rename_formula] in a;rewrite ArithmeticTermTowerBounds.iterate_rename,source_ren in a;exact a.
 - intros L g y u H h raw steps;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (go L (fun i=>g(f i)) y u H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h)).
   + unfold src in raw|-*;cbn [digit moved] in raw|-*;repeat rewrite ArithmeticTermTowerBounds.iterate_rename in raw|-*;repeat rewrite ArithmeticEquality.rename_term_comp in raw;exact raw.
   + eapply (eq_rect _ (derives L) steps);unfold trace,act,dst;repeat rewrite ArithmeticTermTowerBounds.iterate_rename;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
End ArithmeticProjectedNormalSweeps.
Print Assumptions ArithmeticProjectedNormalSweeps.normal.
