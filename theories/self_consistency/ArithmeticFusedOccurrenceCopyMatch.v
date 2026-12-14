(** Match a retained ranked source with the physical active copy. Its
    complete old child rows are projections of the one selected old
    row; the target children are the actual current rank derivation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticStampGuardCompaction ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformLambdaView ArithmeticUniformSweepChildren ArithmeticUniformSweepBetaSource
 ArithmeticSelectedStampProgram ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyMatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation site:=ArithmeticFusedOccurrenceCopyActiveRoutes.site. Local Abbreviation maps:=ArithmeticFusedOccurrenceCopyActiveRoutes.maps.
Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyActiveLayer.goal. Local Abbreviation location:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation obs:=(ArithmeticFusedOccurrenceCopyInduction.observer 10). Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Definition material Q p cb P (s r:fs)b v(z w:fs):=let e:=settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)) in
 And(row p(w 2)(Succ(z 1))(w 0)(w 1)(w 3)(w 4))(And(good Q p(Succ(z 1))(w 0)(w 1))
 (And(action e(w 8)(z 1)(w 5)(w 6)(w 7)Zero)(And(sel p(Succ(z 1))(w 8)(w 0)(w 1)(w 7))(moves cb(w 8)(w 5)(w 6)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z))))).
Lemma describe Q p cb P s r b v z w:site Q p cb P s r b v z w=material Q p cb P s r b v z w.
Proof.
 unfold site,material,ArithmeticFusedOccurrenceCopyActive.body.
 set(e:=settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7))).
 assert (E:forall i,obs e i=p i) by apply ArithmeticFusedOccurrenceCopyInduction.recover.
 rewrite (ArithmeticUniformSweepActions.row_ext _ p _ _ _ _ _ _ E),(ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ E).
 unfold sel,guard,ArithmeticUniformStampObservers.rank_size,ArithmeticStampGuardCompaction.size;repeat rewrite E;reflexivity.
Qed.
Definition old_bit (b v ov:bool):=if b then v else ov.
Definition old_rule b v ov:=shape b(old_bit b v ov).
Lemma match_kind b v ov:ArithmeticFusedOccurrenceCopyShiftOrigin.ranked(ArithmeticFusedOccurrenceCopyShiftChildren.node b v)ov=old_rule b v ov.
Proof. destruct b,v;reflexivity. Qed.
Definition realign G p d n t l g h D N T L Y H
 (ed:derives G(Eq D d))(en:derives G(Eq N n))(et:derives G(Eq T t))(el:derives G(Eq L l))(eg:derives G(Eq Y g))(eh:derives G(Eq H h))(O:derives G(row p d n t l g h)):derives G(row p D N T L Y H).
Proof.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact O]|apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact O]|eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact O]]];
 repeat first[split|apply eq_reflexivity|apply symmetry;assumption|exact tt].
Defined.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem kept G Q p callbit s r P cb d b v z w ov o
 (F:frame G p callbit s d r P)(M:derives G(cm cb))(pol:maps G Q p cb P s r)
 (top:derives G(current p b v z))(after:data G(shape b v)(pars p)z)(stored:derives G(site Q p cb P s r b v z w))
 (ed:derives G(Eq(o 0)(w 2)))(en:derives G(Eq(o 1)(Succ(z 1))))(et:derives G(Eq(source(old_rule b v ov)o)(w 0)))
 (el:derives G(Eq(stamp(old_rule b v ov)o)(w 1)))(eg:derives G(Eq(grade(old_rule b v ov)o)(w 3)))(eh:derives G(Eq(flag(old_rule b v ov))(w 4)))
 (children:data G(old_rule b v ov)(pars p)o):derives G(goal Q p cb P s r b v z).
Proof.
 rewrite describe in stored;pose (q:=old_rule b v ov);pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (old:=realign G p _ _ _ _ _ _ _ _ _ _ _ _ ed en et el eg eh (and_left _ _ _ stored)).
 pose (kids:=ArithmeticUniformSweepChildren.rows G p b(old_bit b v ov)o mm old children).
 assert (T:derives G(Eq(binary(tag b v)(o 2)(o 3))(w 0))) by (destruct b,v,ov;exact et).
 assert (L:derives G(Eq(mark b(grade q o)(o 10)(o 4)(o 5))(w 1))) by (destruct b,v,ov;exact el).
 assert (bundle:location G Q p cb P s r b v z(o 2)(o 3)(grade q o)(o 10)(o 4)(o 5)(o 0)(o 6)(first_flag q o)(o 7)(second_flag q o)(w 8)(w 5)(w 6)(w 7)).
 { constructor.
   - exact top.
   - exact after.
   - eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply symmetry;exact T|apply symmetry;exact L|get stored].
   - eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|exact en|apply eq_reflexivity|eapply and_left;exact kids].
   - eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity| |apply eq_reflexivity|eapply and_right;exact kids].
     destruct b,v,ov;first[apply successor;exact en|exact en].
   - get stored.
   - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact stored];repeat first[split|apply eq_reflexivity|apply symmetry;first[exact T|exact L]|exact tt].
   - pose (act:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ stored)))).
     apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact act]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact act]];
     repeat first[split|apply eq_reflexivity|apply symmetry;first[exact T|exact L]|exact tt]. }
 eapply ArithmeticFusedOccurrenceCopyActiveLayer.kept;[exact F|exact M|exact bundle|].
 exact (ArithmeticFusedOccurrenceCopyActiveRoutes.retained G Q p cb P s r pol b v z(o 2)(o 3)(grade q o)(o 10)(o 4)(o 5)(o 0)(o 6)(first_flag q o)(o 7)(second_flag q o)(w 8)(w 5)(w 6)(w 7)bundle).
Qed.
End ArithmeticFusedOccurrenceCopyMatch.
Print Assumptions ArithmeticFusedOccurrenceCopyMatch.kept.
