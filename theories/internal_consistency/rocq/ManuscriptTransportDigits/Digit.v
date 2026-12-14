(** The premise list is ten binary constructors shorter than a rule-12/13
    node. Select its actual tower digit and compare it to the formation end. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths.
From ManuscriptBinderBudget Require Funding Length.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticSourceStageSelection ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticTypedSourceTreeViews ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Definition pos(t:env)l:=SourceLengths.index 814(t 15)l.
Definition mark t l lo:=ArithmeticBoundedDigits.digitF(t 14)(t 13)(pos t l)lo.
Definition use G t cs Z:=forall J f,mv G J f->forall b l lo,
 derives J(SourceLengths.binary_row(rn f(t 20))(rn f(t 21))(rn f cs)b l)->
 derives J(mark(act f t)l lo)-> le J(pos(act f t)l)(rn f(t 11))->
 le J(rn f(t 20))lo->le J(it 5396 lo)(rn f(t 0))->derives J(rename_formula f Z).
Lemma carry G t cs Z J f(m:mv G J f)(go:use G t cs Z):use J(act f t)(rn f cs)(rename_formula f Z).
Proof. intros K g v b l lo bin dg top low high. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go K _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)b l lo);try exact dg.
 all:unfold act,mark,pos in *;rewrite !ArithmeticEquality.rename_term_comp in *;assumption.
Qed.
Lemma select G t cs b l Z (entry:derives G(TraceEntry.entry t))(bin:derives G(SourceLengths.binary_row(t 20)(t 21)cs b l))
 (gap:le G(adv 10 l)(t 10))(go:use G t cs Z):derives G Z.
Proof.
 pose(F:=and_left _ _ _ entry). pose(fd:=and_right _ _ _(and_right _ _ _ F)).
 pose(sg:=and_left _ _ _ fd). pose(start:=and_right _ _ _ fd).
 pose(D:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 assert(stop:le G(Formation.stop t)(t 11)).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(PriorOccurrence.inside _ (TraceEntry.initial t) Zero F(zero _ _))]. }
 assert(room:le G(adv 8140(pos t l))(Formation.stop t)).
 { eapply transitive;[exact(Funding.blocks 10 G(t 15)l)|apply SourceLengths.index_mono,gap]. }
 assert(above:le G(t 15)(pos t l))by(apply ArithmeticAdditionCancellation.extend_right).
 assert(top:le G(pos t l)(t 11)).
 { eapply transitive;[|exact stop]. eapply transitive;[|exact room].
   eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (pos t l) _ sg top);intros J f lo m bound hit.
 pose proof(m _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 pose proof(m _ (and_left _ _ _ start))as seed;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in seed.
 pose proof(m _ D)as endrow;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in endrow.
 pose proof(m _ bin)as bits;rewrite SourceLengths.binary_ren in bits.
 assert(left:le J(rn f(t 20))lo).
 { eapply transitive;[exact(m _ (and_left _ _ _(and_right _ _ _ start)))|].
   eapply(ArithmeticSourceWindowBudget.repeated 0);[exact tower|exact(m _ above)|exact(m _ top)|exact seed|exact hit]. }
 assert(right:le J(it 8140 lo)(rn f(t 0))).
 { eapply ArithmeticSourceWindowBudget.repeated;[exact tower| |exact(m _ stop)|exact hit|exact endrow].
   pose proof(m _ room)as gap0;cbn [rename_formula]in gap0;rewrite ArithmeticTowerFixedIteration.advance_rename in gap0;exact gap0. }
 apply(go J f m(rn f b)(rn f l)lo bits);[unfold mark,pos;unfold pos in hit;rewrite SourceLengths.index_ren in hit;exact hit|
  pose proof(m _ top)as lim;cbn [rename_formula]in lim;unfold pos in lim|-*;rewrite SourceLengths.index_ren in lim;exact lim|
  exact left|exact(transitive _ _ _ _(ArithmeticTermTowerBounds.height_monotone 5396 8140 ltac:(vm_compute;lia) J lo)right)].
Qed.
Local Abbreviation node j tag xs cs:=(pair_term j(pair_term(pair_term tag(codes xs))cs)).
Theorem from_node G t j tag xs cs Z (count:7<=length xs)(entry:derives G(TraceEntry.entry t))
 (cap:le G(node j tag xs cs)(t 8))(site:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(node j tag xs cs)))
 (go:use G t cs Z):derives G Z.
Proof.
 pose(F:=and_left _ _ _ entry). pose(md:=and_left _ _ _ F). pose(root:=and_left _ _ _(and_left _ _ _(and_right _ _ _ F))).
 pose(fits:=transitive _ _ _ _ cap(Payment.within _ _ _ _ _ 0 root)).
 pose(bytes:=Binary.from_occurrence _ _ _ _ _ _ _ md root fits site).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bytes].
 match goal with |-derives (?T::?Ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(t 20)T);
 pose(bin:=and_left _ _ _(here Ctx T));pose(size:=and_right _ _ _(here Ctx T))end.
 pose proof(m _ md)as raw;rewrite model_rename in raw.
 pose(next:=carry _ _ _ _ _ _ m go).
 pose proof(m _ entry)as start;rewrite TraceEntry.entry_ren in start.
 clearbody bin;unfold shift_term in bin;cbn [ArithmeticQuantifierBlocks.raise]in bin.
match type of bin with derives ?Ctx _ => change(derives Ctx (SourceLengths.binary_row(rn (fun i=>2+i)(t 20))(rn (fun i=>2+i)(t 21))(rn (fun i=>2+i)(node j tag xs cs))(Var 1)(Var 0)))in bin end.
 rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in bin.
 eapply(Length.child_list _ _ _ _ _ _ _ _ _ _ ltac:(rewrite length_map;exact count)raw bin).
 intros J f mv0 b l bits gap.
 pose proof(mv0 _ start)as ent;rewrite TraceEntry.entry_ren in ent.
 eapply(select J (act f(act (fun i=>2+i)t)) _ b l _ ent bits (transitive _ _ _ _ gap(mv0 _ size))).
 exact(carry _ _ _ _ _ _ mv0 next).
Qed.
Print Assumptions from_node.
