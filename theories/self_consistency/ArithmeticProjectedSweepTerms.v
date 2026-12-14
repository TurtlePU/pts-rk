(** A separately computed child history fits the terminal tower digit,
    including the depth of its endpoint. The workspace for storing its
    digits is larger than this bound on its term. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticParallelPassModels ArithmeticParallelRoundSortAgreement
 ArithmeticParallelRoundResources ArithmeticParallelRoundsCertificate ArithmeticGreedyProductFunding ArithmeticGreedyProductProjection
 ArithmeticSuperdevelopmentHistoryBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerPrefixDigits ArithmeticTowerLocalPrefix
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedRawInput.
Module ArithmeticProjectedSweepTerms.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation world:=ArithmeticParallelRoundSortAgreement.world.
Lemma last_ren j l f:rn f (last j l)=last (rn f j)(rn f l). Proof. reflexivity. Qed.
Definition result M p n x l y H:=And (hist (runs M)(p 4) n x y l H)(Le (Add n y) M).
Lemma result_ren M p n x l y H f:rename_formula f (result M p n x l y H)=result (rn f M)(act f p)(rn f n)(rn f x)(rn f l)(rn f y)(rn f H).
Proof. unfold result;cbn [rename_formula rename_term];rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticParallelPassBounds.runs_rename;reflexivity. Qed.
Local Ltac carry m H rule:=let v:=fresh in pose proof (m _ H) as v;rewrite rule in v;exact v.
Definition local G M h b T p j w n x l B (P:derives G (ready M p)) (SG:derives G (seg h M b T)) (J:derives G (digit T b j w)) (D:derives G (digit T b h M))
 (L:derives G (Le (last j l) h)) (X:derives G (Le (Add n x) w)) (S0:scoped G n x)
 (go:forall K f y H,ext G K f->derives K (result (rn f M)(act f p)(rn f n)(rn f x)(rn f l) y H)->derives K (rename_formula f B)):derives G B.
Proof.
 destruct S0 as [C [R [mr sx]]].
 pose proof (ArithmeticParallelRoundsCertificate.scoped_input G h M b T n p x l j w C R P mr SG L J X sx) as input.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input))) as scope.
 pose proof (ArithmeticGreedyProductFunding.input _ _ _ _ _ _ _ _ _ _ _ _ _ mr P SG L J X sx) as trace.
 eapply ArithmeticGreedyProductProjection.open_trace;[exact trace|];intros K f y H m cy ch path;eapply (go _ f y H m).
 rewrite ArithmeticParallelPassBounds.runs_rename in path;apply and_intro;[exact path|].
 pose (q:=act f p);pose (V:=rn f M).
 assert (pr:derives K (ready V q)) by (carry m P ArithmeticParallelPassBounds.ready_rename).
 eapply and_left;eapply (ArithmeticSuperdevelopmentHistoryBounds.any_digit K q (world V q)(rn f h) V (rn f b)(rn f T)(rn f n)(rn f x) y (rn f l) H (rn f j)(rn f w) Zero y (rn f h) V);
 [exact pr|apply ArithmeticParallelRoundSortAgreement.frame;exact pr|carry m SG ArithmeticTowerRowSyntax.segment_rename|pose proof (m _ L) as ll;cbn [rename_formula] in ll;rewrite last_ren in ll;exact ll|apply reflexive|exact path|carry m J ArithmeticBoundedDigitSubstitution.bounded_digit_rename|carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename|exact (m _ X)| |apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact path].
 change (derives G (ArithmeticParallelPassData.scope M p n x)) in scope;carry m scope ArithmeticParallelPassData.scope_rename.
Qed.
Theorem within G M h b T p j w n x l stop v B (P:derives G (ready v p)) (SG:derives G (seg h M b T)) (J:derives G (digit T b j w)) (D:derives G (digit T b stop v))
 (L:derives G (Le (last j l) stop)) (K:derives G (Le stop h)) (X:derives G (Le (Add n x) w)) (S0:scoped G n x)
 (go:forall H g y I,ext G H g->derives H (result (rn g v)(act g p)(rn g n)(rn g x)(rn g l) y I)->derives H (rename_formula g B)):derives G B.
Proof.
 eapply (ArithmeticTowerLocalPrefix.with_prefix G h M b T stop v);[exact SG|exact K|exact D|].
 intros A f m U tw data;pose proof (m _ L) as ll;cbn [rename_formula] in ll;rewrite last_ren in ll.
 eapply (local A (rn f v)(rn f stop)(Succ(rn f v)) U (act f p)(rn f j)(rn f w)(rn f n)(rn f x)(rn f l));[carry m P ArithmeticParallelPassBounds.ready_rename|exact tw| | |exact ll|exact (m _ X)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m S0)|].
 - eapply ArithmeticTowerPrefixDigits.retrieve;[exact data|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact ll]|carry m J ArithmeticBoundedDigitSubstitution.bounded_digit_rename].
 - eapply ArithmeticTowerPrefixDigits.retrieve;[exact data|apply reflexive|carry m D ArithmeticBoundedDigitSubstitution.bounded_digit_rename].
 - intros V g y H mh res;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go _ (fun i=>g(f i)) y H (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)).
   eapply (eq_rect _ (derives V) res);unfold result,act;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
End ArithmeticProjectedSweepTerms.
Print Assumptions ArithmeticProjectedSweepTerms.within.
