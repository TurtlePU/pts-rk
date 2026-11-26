(** At a generated application, read the real returning operand and its
    cutoff-dependent offset. A variable-headed source operator and a
    variable-headed incoming operand suffice for the resulting caller,
    at every depth and pair of prices. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyActiveLayer
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineOffset ArithmeticFusedOccurrenceCopySpineSubstitution ArithmeticFusedOccurrenceCopySpineRegistered
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineGenerated.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible. Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation view:=ArithmeticFusedOccurrenceCopyOperatorView.cell.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q)).
Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation var:=(unary TVar). Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Definition change G D t u(E:derives G(Eq t u))(H:derives G(inert D t)):derives G(inert D u).
Proof. apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros K f Z mv room M;pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in h.
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact(mv _ E)|eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact room|exact M|exact h]]. Defined.
Theorem variable G Q p cb P s r old d w c i j(V:view G p cb P s r old d w)(N:derives G(Eq(w 7)(var c))):derives G(key(fixed(grant Q))true p(w 0)(w 7)(w 8)i j).
Proof. pose(tgt:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ V).
 eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[exact tgt|eapply change;[apply symmetry;exact N|apply ArithmeticFusedOccurrenceCopySpineClosed.variable]].
 eapply transitive;[eapply left_equality;[exact N|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 tgt)]|apply ArithmeticLiftedPassRows.rank_room].
Qed.
Theorem operand G Q p q d old s r(R:derives G(ready p q))(A:derives G(call(full Q)p d old s r))(H:derives G(eligible p(s 3))):derives G(eligible p(r 6)).
Proof. eapply(ArithmeticFusedOccurrenceCopySpineRegistered.sweep G p q(s 1)(s 3)(s 5)(r 6)(r 7));[exact R|eapply and_right;exact(ArithmeticLiftedPassEdges.children G(core Q)p d(Application old)s _ _ _ _ _ _ A)|exact H]. Qed.
Theorem offset G p cb P s r old d w(V:view G p cb P s r old d w)(H:derives G(eligible p(r 6))):derives G(Imp(Le(w 2)(carrier p))(eligible p(w 2))).
Proof.
 destruct V as [F M active src cp prev tgt];pose(Fam:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F);pose(cond:=and_left _ _ _ Fam);pose(coh:=ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ cond).
 pose(eq:=and_left _ _ _ active);pose(action:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ active))).
 assert(K:derives G(Le(w 1)(carrier p)))by(eapply transitive;[eapply transitive;[eapply right_equality;[apply symmetry;exact eq|apply ArithmeticDigitBounds.extend_left]|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 1 tgt)]|apply ArithmeticLiftedPassRows.rank_room]).
 apply imp_intro;eapply ArithmeticFusedOccurrenceCopySpineOffset.move;[apply under;exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ coh)|apply zero|apply under;exact K|apply here|apply under;exact action|apply under;exact H].
Qed.
Theorem retained G Q p cb P s r old d w i j(V:view G p cb P s r old d w)(H:derives G(eligible p(w 5)))(Y:derives G(eligible p(r 6))):derives G(key(fixed(grant Q))true p(w 0)(w 7)(w 8)i j).
Proof.
 pose(tgt:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ V);pose(tb:=ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ V);pose(cp:=ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ V).
 eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[exact tgt|].
 eapply(ArithmeticFusedOccurrenceCopySpineSubstitution.move G(carrier p)(cb 0)(cb 1)(w 1)(w 2)(w 5)(w 7));[eapply and_left;exact tb|exact(offset G p cb P s r old d w V Y)|eapply transitive;[exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 tgt)|apply ArithmeticLiftedPassRows.rank_room]|eapply and_left;exact cp|exact H].
Qed.
Theorem selected G Q p cb P s r old d w i j(V:view G p cb P s r old d w)(N:derives G(hit cb(w 1)(w 5)))(Y:derives G(eligible p(r 6))):derives G(key(fixed(grant Q))true p(w 0)(w 7)(w 8)i j).
Proof.
 pose(tgt:=ArithmeticFusedOccurrenceCopyOperatorView.current _ _ _ _ _ _ _ _ _ V);pose(tb:=ArithmeticFusedOccurrenceCopyOperatorView.tables _ _ _ _ _ _ _ _ _ V);pose(cp:=ArithmeticFusedOccurrenceCopyOperatorView.copy _ _ _ _ _ _ _ _ _ V).
 pose(same:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.selected G cb(w 1)(w 2)(w 3)(w 5)(w 6)(w 7)(w 8)tb cp N)).
 eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[exact tgt|eapply change;[apply symmetry;exact same|]].
 eapply imp_elim;[exact(offset G p cb P s r old d w V Y)|eapply left_equality;[exact same|eapply transitive;[exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 tgt)|apply ArithmeticLiftedPassRows.rank_room]]].
Qed.
Theorem at_application G Q p cb P q s r old d v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r P)(M:derives G(cm cb))(L:loc G(fixed(grant Q))p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g)
 (R:derives G(ready p q))(A:derives G(call(full(fixed(grant Q)))p d old s r))(H:derives G(eligible p f))(Y:derives G(eligible p(s 3))):
 ArithmeticFusedOccurrenceCopyActiveLayer.route G(fixed(grant Q))p false v z f x j i fl xl xg.
Proof.
 pose(cell:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G(grant Q)p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M L).
 apply imp_intro;apply under;eapply(retained _ Q _ _ _ _ _ _ _ _ xg j cell);[exact H|exact(operand G(fixed(grant Q))p q d old s r R A Y)].
Qed.
End ArithmeticFusedOccurrenceCopySpineGenerated.
Print Assumptions ArithmeticFusedOccurrenceCopySpineGenerated.at_application.
