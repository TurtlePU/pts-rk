(** Compute the hidden product classifier of an application and project its
    actual raw substitutions and both child histories. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses
 ArithmeticSourceLocations ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedClassifierHistory
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticProductResidualHistories ArithmeticLambdaWorkerProfile
 ArithmeticSourceStageSelection ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Module ArithmeticNeutralProductHistory.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation cap:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Definition raw mid:=it 153 (it 21 (src mid)).
Lemma raw_ren mid f:rn f (raw mid)=raw (moved f mid).
Proof. unfold raw,src;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem observe G e mid r v p Q n k x C f A B X (W:paid G e mid r v) (P:derives G (ready (cap v) p))
 (M:derives G (mods (at_model mid))) (V:derives G (mods Q)) (A0:derives G (nf Q n x)) (T:derives G (ty (at_model mid)(Succ n) C f (pi A B)))
 (K:derives G (Le k n))(U:derives G (Le x (it 21 (src mid))))
 (go:forall J g R q u lift a b l h L H,ext G J g->derives J (model (rn g (raw mid)) R (Succ(rn g (raw mid))))->derives J (fr q)->
 derives J (br (rn g (raw mid)) R q (rn g n)(rn g k)(rn g x)(rn g A)(rn g B) u (rn g r) lift a b l h L H)->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticProjectedClassifierHistory.classifier G e mid r v p Q n k x C f (pi A B) X W P M V A0 T K U).
 intros J g y u trace m val path;destruct val as [R0 original sub sy by0].
 pose proof (m _ P) as pp;rewrite ArithmeticParallelPassBounds.ready_rename in pp;pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ pp) as frm.
 pose (f0:=sh (rn g (cap v))(act g p));rewrite ArithmeticBinaryConstructors.binary_rename in sub.
 eapply (ArithmeticProductResidualHistories.observe J f0 (it 153 (rn g (it 21 (src mid)))) R0 (rn g n)(rn g k)(rn g x)(rn g A)(rn g B) y u (rn g r));[exact frm|exact original|exact sub|eapply ArithmeticLambdaWorkerProfile.prefix_value;eapply and_left;exact path|].
 intros Z h q lift a b l t L H mv fm bs;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mv _ original) as mm;rewrite model_rename in mm.
 pose (comp:=fun i=>h (g i)).
 eapply (go Z comp (rn h R0) q (rn h u) lift a b l t L H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv));[|exact fm|].
 - unfold comp,raw;cbn [rename_term] in mm;repeat first [rewrite ArithmeticTermTowerBounds.iterate_rename in mm|rewrite ArithmeticEquality.rename_term_comp in mm];repeat rewrite ArithmeticTermTowerBounds.iterate_rename;exact mm.
 - unfold comp,raw;cbn [rename_term] in bs;repeat first [rewrite ArithmeticTermTowerBounds.iterate_rename in bs|rewrite ArithmeticEquality.rename_term_comp in bs];repeat rewrite ArithmeticTermTowerBounds.iterate_rename;exact bs.
Qed.
End ArithmeticNeutralProductHistory.
Print Assumptions ArithmeticNeutralProductHistory.observe.
