(** Four disjoint uses of the original cubic reserve. Original equality
    starts first, then comparison uses the sum of the two proof codes.
    Certificate construction and the probe's pass tape occupy the tail. *)
From Stdlib Require Import List Lia.
From ManuscriptPassSize Require SourceSlots StageBudget TraceWindow RankWindow.
From PTSrk.SelfConsistency Require Import ArithmeticSourceRootReserve ArithmeticTypedSourceTreeViews
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticProductComparison
 ArithmeticTowerFixedIteration ArithmeticNumeralExponent ArithmeticTermTowerBounds ArithmeticNumeralDeductions
 ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition twice c:=Add c c.
Definition four c:=twice(twice c).
Local Abbreviation rate k := (Exp(numeral k)).
Local Abbreviation times k c:=(Mul(rate k)c).

Lemma literal_floor G j r cs c (s:derives G(Eq(pair_term j(pair_term r cs))c)):
 derives G(Le(numeral 1024)c).
Proof.
 eapply right_equality;[exact s|]. unfold pair_term at 1.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[apply(ArithmeticNumeralDeductions.multiply 32 32)|].
 apply ArithmeticProductComparison.monotone. all: eapply transitive;[apply ArithmeticPairDeductions.tag_bound|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma root_floor G W R c j (raw:derives G(model W R(Succ W)))(tree:derives G(fact R(Succ W)Tree[c;j])):
 derives G(Le(numeral 1024)c).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticTypedSourceTreeViews.unpack_node _ _ _ _ _ raw tree)].
 unfold ArithmeticQuantifierBlocks.raise;cbn[rename_formula];rewrite ArithmeticCallSyntax.numeral_rename.
 eapply literal_floor; eapply and_left;apply here.
Qed.

Lemma double_price G k c:derives G(Eq(times k (twice c))(times (S k)c)).
Proof.
 eapply transitivity;[apply ArithmeticMultiplicationLaws.distribute_right|].
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply multiplication_left,symmetry,arithmetic,exponent_successor.
Qed.
Lemma join G k c x y (l:derives G(Le x(times k c)))(r:derives G(Le y(times k c))):
 derives G(Le(Add x y)(times(S k)c)).
Proof.
 eapply transitive;[exact(ArithmeticAdditionOrder.monotone _ _ _ _ _ l r)|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_right|].
 eapply right_equality;[apply double_price|apply reflexive].
Qed.
Lemma cost G c m k (size:k<=14)(slots:derives G(Le m(four c))):derives G(Le(times k m)(times 16 c)).
Proof.
 eapply transitive with(t:=times 14(four c));[apply ArithmeticProductComparison.monotone;[apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order,size|exact slots]|].
 eapply right_equality;[apply(double_price G 15 c)|].
 eapply right_equality;[apply(double_price G 14(twice c))|apply reflexive].
Qed.
Lemma square G c (large:derives G(Le(numeral 1024)c)):derives G(Le(rate 18)(Mul c c)).
Proof.
 assert (nine:derives G(Le(rate 9)c)).
 { eapply transitive;[eapply left_equality;[apply symmetry,(ArithmeticNumeralExponent.power 9)|apply(ArithmeticNumeralDeductions.order 1024 512);lia]|exact large]. }
 eapply left_equality with(s:=Exp(Add(numeral 9)(numeral 9)));[apply exponential,ArithmeticNumeralDeductions.add|].
 eapply left_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply ArithmeticProductComparison.monotone;exact nine.
Qed.

Definition compare_base start l c:=SourceSlots.source start l (Succ c).
Definition comparison base r:=Add base(Mul SourceSlots.block(Succ r)).
Definition typing_base start l c:=comparison(compare_base start l c)(twice c).
Definition typing base m:=Add base(Mul SourceSlots.block m).
Definition open_base start l c:=typing(typing_base start l c)(Succ c).
Definition end_position start l c k:=Add(open_base start l c)(Mul StageBudget.rate(Succ k)).

Lemma reserve G c i j m k (large:derives G(Le(numeral 1024)c))
 (a:derives G(Le i(four c)))(b:derives G(Le j(four c)))
 (d:derives G(Le m(four c)))(e:derives G(Le(Succ k)(four c))):
 derives G(Le(Add(times 14 i)(Add(times 14 j)(Add(times 14 m)(times 11(Succ k)))))
  (Mul c(Mul c c))).
Proof.
 eapply left_equality;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitive with(t:=times 18 c).
 - eapply(join G 17);eapply(join G 16);apply cost;try lia;assumption.
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
   apply ArithmeticProductComparison.monotone;[apply reflexive|apply square,large].
Qed.
Lemma slot_count G c (large:derives G(Le(numeral 1024)c)):
 derives G(Le(Succ(Succ(twice c)))(four c)).
Proof.
 eapply left_equality;[apply symmetry,(ArithmeticTowerFixedIteration.advance_add 2)|].
 apply ArithmeticAdditionOrder.right_monotone. eapply transitive;[apply(ArithmeticNumeralDeductions.order 1024 2);lia|].
 eapply transitive;[exact large|apply ArithmeticAdditionCancellation.extend_right].
Qed.

Theorem fits G W R p c t l h M b T start v k
 (input:derives G(RankWindow.input W R p c t l h M b T start v))(rounds:derives G(Le k(Succ c))):
 derives G(Le(end_position start l c k)h).
Proof.
 pose(raw:=and_left _ _ _ input). pose(root:=and_left _ _ _ (and_right _ _ _ input)).
 pose(large:=root_floor G W R c _ raw (and_right _ _ _ root)).
 pose(padded:=slot_count _ _ large).
 pose(two:=ArithmeticAdditionCancellation.extend_right G c c).
 pose(double:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ two).
 pose(mid:=successor_right _ _ _ (reflexive G (Succ(twice c)))).
 pose(i:=transitive _ _ _ _ double (transitive _ _ _ _ mid padded)).
 pose(j:=transitive _ _ _ _ mid padded).
 pose(k0:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (transitive _ _ _ _ rounds double)).
 pose(bound:=reserve G c (Succ c)(Succ(twice c))(Succ c) k large i j i (transitive _ _ _ _ k0 padded)).
 unfold end_position,open_base,typing,typing_base,comparison,compare_base,SourceSlots.source.
 do 4 (eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|]).
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone;exact bound|].
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ input))))).
Qed.
Print Assumptions fits.
