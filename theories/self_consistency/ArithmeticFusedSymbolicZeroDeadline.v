(** A zero-cap occurrence at any remaining source digit fixes the eventual
    endpoint. The normal and atomic-normal certificates belong to the actual
    scoring observer, independently of the source's pass table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticDigitBounds ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelNormalEndpoint
 ArithmeticParallelPassObservation ArithmeticWorkerBodyParallelProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedRedexZeroSyntax ArithmeticRankedRedexZero
 ArithmeticTypedSourceParallelContractum ArithmeticOccurrenceRoutes ArithmeticRetainedRouteSyntax ArithmeticOccurrenceRouteLive ArithmeticSelectedSourceHistories
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSweepErasure ArithmeticFusedSymbolicSelectedRoute.
Module ArithmeticFusedSymbolicZeroDeadline.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation marked:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation rt:=ArithmeticOccurrenceRoutes.tables. Local Abbreviation prep:=ArithmeticFusedSymbolicSweepErasure.prepared.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation zero_models:=ArithmeticRankedRedexZeroSyntax.models. Local Abbreviation result:=ArithmeticRankedRedexZeroSyntax.result.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry. Local Abbreviation selected:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation start:=ArithmeticFusedSymbolicSelectedRoute.start. Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition comparison (q Z:fs) B (i:nat):=match i with 0=>Zero|1=>q 1|2=>q 2|3=>Z 7|4=>Z 6|5=>B|6=>Z 2|_=>Z 3 end.
Definition finish G Z q n t l g h root out len L i (M:derives G (zero_models Z))(Q:derives G (frm q))
 (row:derives G (entry Z Zero n t l g h))(bound:derives G (Le i len))(digit:derives G (digitF L (Succ(q 0))i t))
 (H:derives G (hist (q 0)(q 5)n root out len L)):derives G (Eq out t).
Proof.
 pose (norm:=ArithmeticRankedRedexZero.normal G Z n t l g h M row).
 pose proof (renaming _ _ S (and_left _ _ _ (and_right _ _ _ M))) as mn;rewrite ArithmeticNormalizedFacts.model_rename in mn.
 pose proof (renaming _ _ S norm) as nf;rewrite ArithmeticNormalizedFacts.fact_rename in nf.
 pose proof (renaming _ _ S Q) as mq;rewrite ArithmeticParallelPassObservation.frame_rename in mq.
 pose proof (renaming _ _ S digit) as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
 pose proof (renaming _ _ S H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (q 1)(Succ(q 2))(Z 7)(Succ(Z 6)))|].
 unfold shift_formula;cbn [rename_formula].
 pose (C:=comparison (ren S q)(ren S Z)(Var 0)).
 match goal with |-derives ?J _=>assert (mc:derives J (frm C)) by
   (apply and_intro;[apply under;eapply and_left;exact mq|apply and_intro;[apply under;exact mn|eapply and_right;apply here]]) end.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (shift_term(q 0))(shift_term(q 5))(shift_term n)(shift_term L)(shift_term len)(shift_term out)(ArithmeticParallelHistoryInvariantSyntax.Pinned (shift_term t))).
 eapply (ArithmeticParallelHistoryInvariant.suffix _ cfg (shift_term i)(shift_term t));[|eapply ArithmeticNormalHistorySyntax.trace_rows;apply under;exact hh|
 eapply ArithmeticNormalHistorySyntax.initial;apply under;exact hh|apply under;exact (renaming _ _ S bound)|apply under;exact d|apply eq_reflexivity].
 eapply (ArithmeticParallelNormalEndpoint.seal _ C (ren S q));[exact mc|apply under;exact mq|apply or_left,under;exact nf].
Qed.
Definition change G Z n m t u h (eqn:derives G (Eq n m))(eqt:derives G (Eq t u))(R:derives G (result Z n t h)):derives G (result Z m u h).
Proof.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact R]|apply imp_intro;eapply ArithmeticFactTransport.transport;[|eapply imp_elim;[apply under;eapply and_right;exact R|apply here]]];
 repeat first [split|exact tt|apply eq_reflexivity|exact eqn|exact eqt|apply under;assumption].
Defined.
Theorem at_selected G Z p v q z n ann t l U e y a d m u b g h r L out i
 (rt0:derives G (rt p))(M:derives G (prep (marked p)(shared v q)))(orig:derives G (start p t l U e y a))
 (route:derives G (live p z d Zero n y a m u b))(H:derives G (selected v q n ann t U r out L))(pos:derives G (Eq (Add d i)r))
 (mz:derives G (zero_models Z))(cap:derives G (entry Z Zero m u b g h)):derives G (And (Eq out u)(result Z n out h)).
Proof.
 pose (actual:=ArithmeticFusedSymbolicSelectedRoute.at_selected G p v q z n ann t l U e y a d m u b r L out i rt0 M orig route H pos).
 pose (level:=and_left _ _ _ actual).
 assert (cap0:derives G (entry Z Zero n u b g h)) by (eapply ArithmeticFactTransport.transport;[|exact cap];repeat first [split|exact tt|apply eq_reflexivity|exact level]).
 pose (K:=shared v q). pose (before:=right_equality G i (Add d i) r pos (ArithmeticDigitBounds.extend_left G d i)).
 pose (eq0:=finish G Z K n u b g h _ out (Succ r)L i mz (and_right _ _ _ (and_right _ _ _ M)) cap0 (successor_right _ _ _ before)
 (and_right _ _ _ actual)(and_left _ _ _ H)).
 apply and_intro;[exact eq0|eapply (change G Z n n u out h);[apply eq_reflexivity|apply symmetry;exact eq0|exact (ArithmeticRankedRedexZero.project G Z n u b g h mz cap0)]].
Qed.
End ArithmeticFusedSymbolicZeroDeadline.
Print Assumptions ArithmeticFusedSymbolicZeroDeadline.at_selected.
