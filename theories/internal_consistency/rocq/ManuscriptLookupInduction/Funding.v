(** Reuse the physical 21-bit split of Focus.dispatch, retaining the actual
    Binary row and entering digit for a query in the fixed original checker. *)
From SourceInduction Require Import Assembler.
From ManuscriptWeakPrice Require Focus Physical Splits Price.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition use_at G e child z Z:=forall J f,extends G J f->forall bits len idx q,
 derives J(request 814(acted f e)(rn f child)bits len idx q)->
 derives J(Le q(rn f(e 3)))->derives J(Le(rn f(e 0))q)->
 derives J(Le(it Price.scope_levels q)(rn f z))->derives J(rename_formula f Z).

Lemma pay G e child bp l L idx z Z (F:derives G(frame e))
 (B:derives G(binary_row(e 0)(e 1)child bp l))
 (gap:derives G(Le(adv 21 l)L))(index_room:derives G(Le(index 814(e 6)L)idx))
 (inside:derives G(Le idx(e 2)))(dst:derives G(digit(e 5)(e 4)idx z))
 (use:use_at G e child z Z):derives G Z.
Proof.
 pose(atrow:=index 814(e 6)l).
 assert(room:derives G(Le(adv Price.scope_levels atrow)idx)).
 { eapply transitive;[apply(Physical.weaker _ _ Focus.supported)|].
   eapply transitive;[apply(Splits.blocks 5 G(e 6)l L (transitive _ _ _ _ (Physical.weaker 5 21 ltac:(lia) G l)gap))|exact index_room]. }
 pose(lo:=transitive _ _ _ _ (Physical.advance_floor Price.scope_levels G atrow)(transitive _ _ _ _ room inside)).
 eapply(with_digit G(e 2)(e 3)(e 4)(e 5)atrow Z(and_left _ _ _ F)lo).
 intros J f q m cap hit. unfold atrow in hit;rewrite index_ren in hit.
 pose proof(m _ F)as FF;rewrite frame_ren in FF.
 pose proof(m _ lo)as ll;cbn [rename_formula]in ll;unfold atrow in ll;rewrite index_ren in ll.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;unfold atrow in fee;rewrite ArithmeticTowerFixedIteration.advance_rename,index_ren in fee.
 moved m B bb. moved m dst DD.
 apply(use J f m(rn f bp)(rn f l)(index 814(rn f(e 6))(rn f l))q).
 - exact(and_intro _ _ _ bb(and_intro _ _ _ (reflexive _ _)(and_intro _ _ _ ll hit))).
 - exact cap.
 - eapply transitive;[exact(and_right _ _ _(and_right _ _ _ FF))|].
   eapply(ArithmeticSourceWindowBudget.repeated 0);[exact(and_left _ _ _ FF)|apply ArithmeticAdditionCancellation.extend_right|exact ll|exact(and_left _ _ _(and_right _ _ _ FF))|exact hit].
 - exact(ArithmeticSourceWindowBudget.repeated Price.scope_levels _ _ _ _ _ _ _ _ _ (and_left _ _ _ FF)fee(m _ inside)hit DD).
Qed.

Lemma compose_use G e child z Z J f (m:extends G J f)(use:use_at G e child z Z):
 use_at J(acted f e)(rn f child)(rn f z)(rename_formula f Z).
Proof.
 intros K g v b l idx q req cap fit fee;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)b l idx q).
 - unfold request,binary_row,acted in *;repeat rewrite rename_term_comp in req;exact req.
 - rewrite <-rename_term_comp;exact cap.
 - rewrite <-rename_term_comp;exact fit.
 - rewrite <-rename_term_comp;exact fee.
Qed.

Theorem first G e c j tag regs child tail bp L idx z Z
 (M:derives G(model(e 0)(e 1)(Succ(e 0))))(F:derives G(frame e))
 (eq:derives G(Eq(pair_term j(pair_term(pair_term tag regs)(pair_term child tail)))c))
 (req:derives G(request 814 e c bp L idx z))(use:use_at G e child z Z):derives G Z.
Proof.
 pose(bits:=and_left _ _ _ req). pose(rr:=and_right _ _ _ req).
 assert(bin:derives G(binary_row(e 0)(e 1)(pair_term j(pair_term(pair_term tag regs)(pair_term child tail)))bp L)).
 { eapply ArithmeticFactTransport.transport;[|exact bits];repeat split;first[exact(symmetry _ _ _ eq)|apply eq_reflexivity|exact tt]. }
 eapply(Splits.child_list _ _ _ _ _ _ _ _ _ _ M bin);intros J f mf listbits listlength lr gap.
 rewrite ArithmeticCallSyntax.pair_rename in lr. moved mf M MM.
 eapply(SourceLengths.split_pair _ _ _ _ _ _ _ _ MM lr);intros K g mg pb lb pt lt br _ sizes.
 pose proof(mg _ gap)as g0;cbn [rename_formula]in g0;rewrite ArithmeticTowerFixedIteration.advance_rename in g0.
 pose(small:=ArithmeticCallBounds.forget_successor _ _ _(SourceLengths.left_gap _ _ _ _ sizes)).
 pose(fit:=transitive _ _ _ _ (Splits.advance_mono 21 _ _ _ small)g0).
 moved mf F F1. moved mg F1 F2.
 pose(index_room:=and_left _ _ _ rr). pose(top:=and_left _ _ _(and_right _ _ _ rr)).
 pose(last:=and_right _ _ _(and_right _ _ _ rr)).
 moved mf index_room i1. moved mg i1 i2. moved mf last d1. moved mg d1 d2.
 exact(pay K(acted g(acted f e)) _ _ _ _ _ _ _ F2 br fit i2(mg _ (mf _ top))d2
 (compose_use _ _ _ _ _ _ _ mg(compose_use _ _ _ _ _ _ _ mf use))).
Qed.
Print Assumptions first.
