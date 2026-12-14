(** An anchored local application supplies its query-table bits at the
    actual physical depth. The bounds use the original typing, the
    preceding selected copy and the real shifted operand in that copy. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder
 ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticSelectedStampWitness ArithmeticRankedRedexProgram
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedPathRows
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedPathQuery ArithmeticFusedSelectedPathTable.
Module ArithmeticFusedSelectedPathKeys.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedPathQuery.ArithmeticFusedSelectedPathQuery.
Local Abbreviation fs:=(nat->term). Local Abbreviation B:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation V:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation vals:=ArithmeticFusedSelectedQuerySource.values. Local Abbreviation marks:=ArithmeticFusedSelectedQuerySource.labels.
Local Abbreviation D:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell.
Local Abbreviation book:=ArithmeticFusedSelectedPathTable.book. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in field q].
Definition outputs G X P w s(H:derives G(whole X P w s)):derives G(And(Le(vals s)(B X w))(Le(marks s)(B X w))).
Proof.
 pose (copy:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))).
 pose (value:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 (and_left _ _ _ copy))).
 pose (mark:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 4 (and_right _ _ _ copy))).
 assert(room:derives G(Le(Add(w 8)(w 10))(B X w)))by(eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 apply and_intro;[eapply transitive;[exact value|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room]]|
 eapply transitive;[exact mark|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room]]].
Qed.
Definition local G X P w s(H:derives G(whole X P w s)):
 derives G(And(Le(s 28)(B X w))(And(Le(s 29)(B X w))(And(Le(s 30)(B X w))(And(Le(s 31)(B X w))(Le(s 32)(B X w)))))).
Proof.
 pose (org:=and_left _ _ _ (and_right _ _ _ H));pose(pos:=and_right _ _ _ (and_right _ _ _ H)).
 pose (ty:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ org))).
 pose (room:=ArithmeticFusedSelectedPathRows.from_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos ty).
 pose (cp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pos))).
 pose (k:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 0 cp)).
 pose (x:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 1 cp)).
 assert(all:derives G(Le(w 8)(Add(ArithmeticFusedSelectedSpineSyntax.width X)(Add(w 8)(w 10)))))by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 pose (en:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ pos))).
 apply and_intro;[eapply transitive;[|apply ArithmeticFusedSelectedQueryCopy.includes_source];apply ArithmeticRankStampNodes.capacity,ArithmeticRankStampNodes.width_le;
  exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ty)|apply and_intro;[field room|apply and_intro;[field room|apply and_intro]]].
 - eapply left_equality;[apply symmetry;exact en|apply ArithmeticAdditionOrder.monotone;[apply ArithmeticOrderDeductions.successor_right,reflexive|eapply transitive;[exact k|exact all]]].
 - eapply transitive;[exact x|eapply transitive;[exact all|apply ArithmeticDigitBounds.extend_left]].
Qed.
Definition extra G X w s (S:derives G(required X s)):forall i,22<=i<28->derives G(Le(s i)(B X w)).
Proof.
 pose(gr:=and_right _ _ _ S);pose(left:=and_left _ _ _ gr);pose(right:=and_right _ _ _ gr).
 intros i h;eapply transitive;[|exact(ArithmeticFusedSelectedQueryCopy.includes_source G X w)];apply ArithmeticRankStampNodes.capacity.
 do 22(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia.
 - apply ArithmeticRankStampNodes.width_le;exact(ArithmeticRankStampNodes.visible G(obs X)_ _ _ _ 2(and_left _ _ _ left)).
 - apply ArithmeticRankStampNodes.width_le;exact(ArithmeticRankStampNodes.visible G(obs X)_ _ _ _ 2(and_left _ _ _ right)).
 - exact(ArithmeticRankStampChildren.num_width G(obs X)_ _ 0(and_right _ _ _ left)).
 - exact(ArithmeticRankStampChildren.num_width G(obs X)_ _ 1(and_right _ _ _ left)).
 - exact(ArithmeticRankStampChildren.num_width G(obs X)_ _ 0(and_right _ _ _ right)).
 - exact(ArithmeticRankStampChildren.num_width G(obs X)_ _ 1(and_right _ _ _ right)).
Qed.
Definition bounds G X P w s (H:derives G(whole X P w s))(spare:forall i,22<=i<28->derives G(Le(s i)(B X w))):forall j,j<33->derives G(Le(s j)(B X w)).
Proof.
 pose(old:=ArithmeticFusedSelectedSpineRows.field_types G X(s 28)(s 29)(s 0)(s 1)(s 2)(D s)(and_left _ _ _ (and_right _ _ _ H))).
 pose(O:=outputs _ _ _ _ _ H);pose(v:=and_left _ _ _ O);pose(m:=and_right _ _ _ O);pose(Z:=local _ _ _ _ _ H).
 assert(b:derives G(Le(pair(s 19)(s 20))(B X w)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact m]).
 intros j h;destruct(Compare_dec.lt_dec j 17)as [in0|beyond].
 - specialize(old j in0);eapply transitive;[|apply ArithmeticFusedSelectedQueryCopy.includes_source];do 17(destruct j as [|j];[exact old|]);lia.
 - destruct(Compare_dec.lt_dec j 22)as [middle|later].
   + do 17(destruct j as [|j];[lia|]);destruct j as [|[|[|[|[|j]]]]];try lia.
     * eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact v].
     * eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact v].
     * eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact b].
     * eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact b].
     * eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact m].
   + destruct(Compare_dec.lt_dec j 28);[apply spare;lia|do 28(destruct j as [|j];[lia|]);destruct j as [|[|[|[|[|j]]]]];first[field Z|lia]].
Qed.
Definition actual r (p s:fs):=match r with Function=>cell p Zero(s 31)(s 17)(s 19)(D s 3)(D s 5)
 |Argument=>cell p Zero(s 31)(s 18)(s 20)(s 25)(s 27)|Caller=>cell p(Succ Zero)(s 31)(vals s)(marks s)(D s 3)(D s 5)end.
Theorem at_position G X P w p r s (M:derives G(book X P w(p 29)))(E:p 30=V X w)(H:derives G(whole X P w s))
 (O:match r return Type with Argument=>derives G(required X s)|_=>forall i,22<=i<28->s i=Zero end):derives G(actual r p s).
Proof.
 assert (spare:forall j,22<=j<28->derives G(Le(s j)(B X w))).
 { destruct r;[|exact(extra G X w s O)|];intros j b;rewrite O by lia;apply zero. }
 pose(S0:=bounds _ _ _ _ _ H spare);pose(outs:=outputs _ _ _ _ _ H).
 assert(one:derives G(Le(Succ Zero)(B X w)))by(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticAdditionCancellation.extend_right]).
 assert(space:derives G(Le(name r s)(V X w)))by(destruct r;unfold name,V,code;cbn zeta;
 repeat first[exact one|apply zero|exact(and_left _ _ _ outs)|exact(and_right _ _ _ outs)|apply reflexive|apply S0;lia|apply ArithmeticStructuralCallBounds.pair_monotone]).
 assert(row:derives G(ArithmeticFusedSelectedPathTable.value X P w(name r s))).
 { eapply(ArithmeticFusedSelectedPathTable.put G X P w r (name r s)s);[apply and_intro;[apply eq_reflexivity|apply and_intro;[exact H|destruct r;first[exact O|apply eq_reflexivity]]]|exact S0]. }
 destruct r;unfold actual;eapply ArithmeticFusedSelectedQuery.install with(A:=ArithmeticFusedSelectedPathTable.predicate X P w);
 [rewrite E;exact M|rewrite E;exact space|rewrite ArithmeticFusedSelectedPathTable.pred_inst;exact row|
  rewrite E;exact M|rewrite E;exact space|rewrite ArithmeticFusedSelectedPathTable.pred_inst;exact row|
  rewrite E;exact M|rewrite E;exact space|rewrite ArithmeticFusedSelectedPathTable.pred_inst;exact row].
Qed.
End ArithmeticFusedSelectedPathKeys.
Print Assumptions ArithmeticFusedSelectedPathKeys.at_position.
