(** For the fixed source query, the only remaining active-copy rule is
    the operator of a retained application. A copied lambda binder and
    any selected variable's shifted operand are reconstructed here. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedSubstitutionNodeData ArithmeticUniformStampObservers ArithmeticUniformLambdaView
 ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStep ArithmeticUniformSweepActions ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepFamily
 ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyActiveRoutes ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyCanonicalBinders
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyResidual.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation route:=ArithmeticFusedOccurrenceCopyActiveLayer.route.
Definition operators G Q p cb P s r:=forall v z f x j i fl xl cap fg fh xg xh k y l g,
 loc G(motive Q)p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g->route G(motive Q)p false v z f x j i fl xl xg.
Theorem maps G Q p cb P s r old d(F:frame G p old s d r P)(M:derives G(cm cb))(A:operators G Q p cb P s r):ArithmeticFusedOccurrenceCopyActiveRoutes.maps G(motive Q)p cb P s r.
Proof.
 constructor.
 - intros b v z f x j i fl xl cap fg fh xg xh k y l g H;destruct b;[destruct v;[eapply ArithmeticFusedOccurrenceCopyCanonicalBinders.copy;[exact F|exact M|exact H]|exact tt]|eapply A;exact H].
 - intros b v z w visible site hit;apply ArithmeticFusedOccurrenceCopyShiftClosure.at_offset;[eapply ArithmeticUniformSweepBetaSource.observers;exact F|eapply and_left;eapply ArithmeticUniformSweepBetaSource.family;exact F].
Qed.
Definition reframe G p old s d r P p' s' r' (ep:forall i,p' i=p i)(es:forall i,s' i=s i)(er:forall i,r' i=r i)(F:frame G p old s d r P):frame G p' old s' d r' P.
Proof.
 destruct F as [m fam tests money room rm cp sc tgt left right ret];constructor.
 - rewrite(ArithmeticFusedOccurrenceCopyShiftClosure.obs_ext p' p ep);exact m.
 - unfold ArithmeticUniformSweepFamily.ready,ArithmeticUniformStampObservers.rank_size;repeat rewrite ep;exact fam.
 - destruct old;unfold constraints;repeat rewrite es;exact tests.
 - rewrite es;exact money.
 - rewrite ep;exact room.
 - repeat rewrite er;exact rm.
 - repeat rewrite er;exact cp.
 - repeat rewrite ep;rewrite es,er;exact sc.
 - repeat rewrite ep;rewrite es,er;exact tgt.
 - unfold ArithmeticUniformSweepBetaSource.lhs,ArithmeticUniformSweepNodeFrame.left_step;rewrite(ArithmeticUniformSweepActions.step_ext p' p _ _ _ _ _ _ _ _ _ ep);destruct old;cbn [first_flag];repeat rewrite es;repeat rewrite er;exact left.
 - unfold ArithmeticUniformSweepBetaSource.rhs,ArithmeticUniformSweepNodeFrame.right_step;rewrite(ArithmeticUniformSweepActions.step_ext p' p _ _ _ _ _ _ _ _ _ ep);destruct old;cbn [second_flag];repeat rewrite es;repeat rewrite er;exact right.
 - unfold ArithmeticUniformSweepBetaSource.binder,ArithmeticUniformLambdaView.parts,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size;repeat rewrite(ArithmeticUniformSweepActions.row_ext p' p _ _ _ _ _ _ ep);repeat rewrite ep;repeat rewrite es;repeat rewrite er;exact ret.
Defined.
Definition needed G Q p cb P s r:=forall K f p' cb' P' s' r',ext G K f->(forall i,p' i=rn f(p i))->(forall i,cb' i=rn f(cb i))->P'=rp f P->
 (forall i,s' i=rn f(s i))->(forall i,r' i=rn f(r i))->operators K Q p' cb' P' s' r'.
Theorem live G Q p cb P s r old d(F:frame G p old s d r P)(M:derives G(cm cb))(A:needed G Q p cb P s r):ArithmeticFusedOccurrenceCopyActiveRoutes.live G(motive Q)p cb P s r.
Proof.
 intros K f p' cb' P' s' r' mv ep ec eP es er;subst P'.
 eapply maps;[eapply(reframe K(ren f p)old(ren f s)(rn f d)(ren f r)(rp f P));[exact ep|exact es|exact er|eapply ArithmeticUniformSweepBeta.lift;[exact mv|exact F]]| |eapply(A K f);[exact mv|exact ep|exact ec|reflexivity|exact es|exact er]].
 pose proof(mv _ M)as m;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m;unfold cm;repeat rewrite ec;exact m.
Qed.
End ArithmeticFusedOccurrenceCopyResidual.
Print Assumptions ArithmeticFusedOccurrenceCopyResidual.live.
