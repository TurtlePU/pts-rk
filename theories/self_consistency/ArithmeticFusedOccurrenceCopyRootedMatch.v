(** Match a retained ranked source with the physical active copy. Its
    complete old child rows are projections of the one selected old
    row; the target children are the actual current rank derivation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopyRooted ArithmeticFusedOccurrenceCopyRootedSite ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRootedBinder ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticStampGuardCompaction ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformLambdaView ArithmeticUniformSweepChildren ArithmeticUniformSweepBetaSource
 ArithmeticSelectedStampProgram ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedMatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation site:=ArithmeticFusedOccurrenceCopyActiveRoutes.site. Local Abbreviation maps:=ArithmeticFusedOccurrenceCopyActiveRoutes.maps.
Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyRootedLayer.goal. Local Abbreviation location:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation obs:=(ArithmeticFusedOccurrenceCopyInduction.observer 10). Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.

Local Abbreviation pos:=ArithmeticFusedOccurrenceCopyRootedChildren.pos. Local Abbreviation room:=ArithmeticFusedOccurrenceCopyRootedChildren.rooms.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size.
Local Abbreviation old_rule:=ArithmeticFusedOccurrenceCopyMatch.old_rule. Local Abbreviation old_bit:=ArithmeticFusedOccurrenceCopyMatch.old_bit. Local Abbreviation realign:=ArithmeticFusedOccurrenceCopyMatch.realign.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation ops:=ArithmeticFusedOccurrenceCopyRootedLayer.operators.
Definition move G Z p basis a k t l u z x e (T:derives G(Eq x t))(L:derives G(Eq e l))(H:derives G(pos Z p basis a k t l u z)):
 derives G(pos Z p basis a k x e u z).
Proof.
 pose(head:=and_left _ _ _ H);pose(tail:=and_right _ _ _ H).
 apply and_intro.
 - apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;exact head];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
   + eapply ArithmeticOrderDeductions.left_equality;[apply symmetry,addition_right;exact T|eapply and_right;exact head].
 - apply and_intro;[eapply ArithmeticOrderDeductions.left_equality;[apply symmetry;exact L|eapply and_left;exact tail]|eapply and_right;exact tail].
Defined.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem kept G Q p callbit s r P cb d b v z w ov o Z basis
 (F:frame G p callbit s d r P)(M:derives G(cm cb))(T0:derives G(model(size(rank p))Z))(B:room G p basis)(pol:ops G Q p cb P s r Z basis)
 (top:derives G(current p b v z))(after:data G(shape b v)(pars p)z)(stored:derives G(site(fixed Q)p cb P s r b v z w))
 (pos0:derives G(pos Z p basis(w 9)(w 8)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)))
 (ed:derives G(Eq(o 0)(w 2)))(en:derives G(Eq(o 1)(Succ(z 1))))(et:derives G(Eq(source(old_rule b v ov)o)(w 0)))
 (el:derives G(Eq(stamp(old_rule b v ov)o)(w 1)))(eg:derives G(Eq(grade(old_rule b v ov)o)(w 3)))(eh:derives G(Eq(flag(old_rule b v ov))(w 4)))
 (children:data G(old_rule b v ov)(pars p)o):derives G(goal(fixed Q)p cb P s r Z basis b v z).
Proof.
 rewrite ArithmeticFusedOccurrenceCopyMatch.describe in stored;pose (q:=old_rule b v ov);pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (old:=realign G p _ _ _ _ _ _ _ _ _ _ _ _ ed en et el eg eh (and_left _ _ _ stored)).
 pose (kids:=ArithmeticUniformSweepChildren.rows G p b(old_bit b v ov)o mm old children).
 assert (T:derives G(Eq(binary(tag b v)(o 2)(o 3))(w 0))) by (destruct b,v,ov;exact et).
 assert (L:derives G(Eq(mark b(grade q o)(o 10)(o 4)(o 5))(w 1))) by (destruct b,v,ov;exact el).
 assert (bundle:location G(fixed Q)p cb P s r b v z(o 2)(o 3)(grade q o)(o 10)(o 4)(o 5)(o 0)(o 6)(first_flag q o)(o 7)(second_flag q o)(w 8)(w 5)(w 6)(w 7)).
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
 eapply(ArithmeticFusedOccurrenceCopyRootedLayer.kept G Q p callbit s r P cb d b v z(o 2)(o 3)(grade q o)(o 10)(o 4)(o 5)(o 0)(o 6)(first_flag q o)(o 7)(second_flag q o)(w 8)(w 5)(w 6)(w 7)Z basis(w 9) F M T0 B pol bundle).
 exact(move G Z p basis(w 9)(w 8)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)_ _ T L pos0).
Qed.
End ArithmeticFusedOccurrenceCopyRootedMatch.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedMatch.kept.
