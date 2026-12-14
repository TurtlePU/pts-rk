(** The induction variable is a sum of two certified physical heights.
    The proof numbers and all formation data stay in their source models.
    A single induction hypothesis at a sum quantifies over every split. *)
From Stdlib Require Import List Arith.PeanoNat Arith.Compare_dec Lia.
From ManuscriptSourceStageTyping Require Import ComparisonQuery ComparisonRows.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require StagePacket Occurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticAdditionOrder
 ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBoundedClauseSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Definition inputs (e a:nat->term) V H r :=
 And(Eq(Add(a 13)(a 14))r)(And(Depth.tree V H(a 0)(a 13))(And(Depth.tree V H(a 1)(a 14))
 (And(fact(e 1)(Succ(e 0))Tree[a 0;tj(a 2)(a 3)(a 4)(a 5)])
 (And(fact(e 1)(Succ(e 0))Tree[a 1;tj(a 2)(a 3)(a 4)(a 6)])
 (And(fact(e 1)(Succ(e 0))Natural[a 2;a 7])
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 0)(a 8)(a 9))
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 1)(a 10)(a 11))
 (ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)r)(a 12))))))))).
Definition branch e a V H r := Imp(inputs e a V H r)(ComparisonQuery.output(sites e)(a 12)(a 7)(a 5)(a 6)(a 8)(a 10)).
Definition level e V H r := alls 15(Add(limit e)r)(branch(RoundLogic.mapped(up 15)e)Var(up 15 V)(up 15 H)(up 15 r)).
Lemma small e V H r:bounded(level e V H r).
Proof. apply alls_bounded,bounded_imp;[unfold inputs,Depth.tree,Depth.row|unfold ComparisonQuery.output];
 repeat first[apply bounded_and|apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply StagePacket.small|constructor]. Qed.
Lemma branch_sub e a V H r f:subst_formula f(branch e a V H r)=
 branch(RoundLogic.mapped(st f)e)(RoundLogic.mapped(st f)a)(st f V)(st f H)(st f r).
Proof. unfold branch,inputs,ComparisonQuery.output,SubjectTags.row,Depth.tree,Depth.row;cbn[subst_formula];
 rewrite !fact_subst,StagePacket.packet_sub,ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold pos,tj;cbn[map st];rewrite !TagPackets.ceiling_sub,!ArithmeticCallSyntax.numeral_subst,!ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Theorem introduce G e V H r
 (step:forall J f a, mv G J f -> derives J(inputs(act f e)a(rn f V)(rn f H)(rn f r)) ->
   derives J(ComparisonQuery.output(sites(act f e))(a 12)(a 7)(a 5)(a 6)(a 8)(a 10))) : derives G(level e V H r).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply(step _ (fun i=>15+i) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.

Theorem read G e V H h k p q d C s T U n x l y j z (all:derives G(level e V H(Add h k)))
 (hp:derives G(Depth.tree V H p h))(hq:derives G(Depth.tree V H q k))
 (left:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))(right:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s U]))
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (lhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l))(rhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y j))
 (bound:derives G(Le z(e 7)))(digit:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)(Add h k))z)):
 derives G(ComparisonQuery.output(sites e)z n T U x y).
Proof.
 pose(a:=fun i=>nth i[p;q;d;C;s;T;U;n;x;l;y;j;z;h;k]Zero).
 pose(old:=ComparisonRows.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right depth lhs rhs bound).
 pose(lower:=ArithmeticAdditionCancellation.extend_right G (limit e)(Add h k)).
 pose(upper:=ArithmeticDigitBounds.extend_left G (limit e)(Add h k)).
 assert(paid:forall i,i<15->derives G(Le(a i)(Add(limit e)(Add h k)))).
 { intros i range;destruct (lt_dec i 13)as [low|high].
   - eapply transitive;[|exact lower]. specialize(old i low).
     do 13 (destruct i as [|i];[exact old|]);lia.
   - destruct (Nat.eq_dec i 13)as [->|ne].
     + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact upper].
     + assert(i=14)by lia;subst i;eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact upper]. }
 pose proof(ArithmeticUniversalBlocks.assigned 15 G _ _ a paid all)as block.
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in block.
 unfold branch,inputs,ComparisonQuery.output,sites,RoundLogic.mapped in block;cbn beta in block;rewrite !ArithmeticLocalAssignments.assign_up in block.
 erewrite (Occurrence.packet_ext _ (sites e)) in block by (intro i;apply ArithmeticLocalAssignments.assign_up).
 apply(imp_elim _ _ _ block);repeat first[exact hp|exact hq|exact left|exact right|exact depth|exact lhs|exact rhs|exact digit|
 apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions introduce.
Print Assumptions read.
