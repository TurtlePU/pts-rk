(** Code-tree sizes of the two literal pass wires, including binary indices
    and the product grades in inactive annotations. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Literals RedexRanks.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationSyntaxBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegree GroundDegreeMarks GroundDegreeShape GroundDegreeCounter
 GroundDegreeObserverRank GroundDegreeRawFamilies GroundDegreeChallenge GroundDegreeBoundedSize.
Import DirectRKernel.Core Codes Rank.RankEstimate.
Unset Implicit Arguments.

Definition weight d w:=32+4*d+2*w.
Definition volume {n}(m:marked n):=code_size(encode_term(full(subject m)))+
 code_size(encode_term(PassMachine.labels m)).
Lemma indices n(i:Fin n):fin_number i<=n.
Proof. induction i;cbn [fin_number];lia. Qed.

Theorem measured n G t m (lab:@GroundDegreeMarks.labels n G t m):forall d w,
 inside G t d -> maxRankLiteral t<=d -> n+nodes t<=w ->
 volume m<=2*weight d w*nodes t.
Proof.
 induction lab;intros d w lim literal room;unfold volume in *.
 all: cbn [inside] in lim;cbn [maxRankLiteral] in literal;
   cbn [nodes] in room |- *.
 - cbn [subject full PassMachine.labels encode_term code_size].
   pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound i);change (code_size(encode_nat 0)) with 1;unfold weight;lia.
 - cbn [subject full PassMachine.labels encode_term code_size].
   pose proof(indices _ i);pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound(fin_number i));unfold weight;lia.
 - destruct lim as [at_product [limA limB]].
   pose proof(at_product _ (tPi H H0))as bound.
   specialize(IHlab1 d w limA ltac:(lia) ltac:(lia));specialize(IHlab2 d w limB ltac:(lia) ltac:(lia)).
   cbn [subject full PassMachine.labels tags encode_term code_size].
   pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound a);
   pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound b).
   change (Nat.max(S a)b<=d)in bound. rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;try change (code_size(encode_nat 0)) with 1;pose proof(eq_refl : weight d w=32+4*d+2*w);lia.
 - destruct lim as [at_lambda [limA limB]].
   pose proof(at_lambda _ (ex_intro _ _ (conj(tLam H H0)(tPi H H1))))as bound.
   specialize(IHlab1 d w limA ltac:(lia) ltac:(lia));specialize(IHlab2 d w limB ltac:(lia) ltac:(lia)).
   cbn [subject full PassMachine.labels tags encode_term code_size].
   pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound a);
   pose proof(PositiveNormalizationSyntaxBounds.nat_code_value_bound b).
   change (Nat.max(S a)b<=d)in bound. rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;try change (code_size(encode_nat 0)) with 1;pose proof(eq_refl : weight d w=32+4*d+2*w);lia.
 - destruct lim as [_ [limF limU]].
   specialize(IHlab1 d w limF ltac:(lia) ltac:(lia));specialize(IHlab2 d w limU ltac:(lia) ltac:(lia)).
   cbn [subject full PassMachine.labels encode_term code_size];rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;try change (code_size(encode_nat 0)) with 1;pose proof(eq_refl : weight d w=32+4*d+2*w);lia.
Qed.
Definition budget d s:=2*weight d s*s.
Theorem closed_wires t T c limit (ty:Typed ε t T)(static:stamp t<=c)(size:nodes t<=limit):
 exists m,GroundDegreeMarks.labels ε t m /\ lambda_max m<=S(c+c) /\ volume m<=budget (S(c+c))limit.
Proof.
 destruct(GroundDegreeRawFamilies.read _ _ _ static ty)as [_ [[_ inside] [_ [m [labels lm]]]]].
 exists m;repeat split;try assumption;unfold budget.
 eapply Nat.le_trans;[apply(measured _ _ _ _ labels _ limit inside);[pose proof(bounds t);lia|lia]|].
 now apply Nat.mul_le_mono_l.
Qed.
Definition equality_budget m n:=let q:=2+Nat.min m n in
 nodes Equality+2+2*nodes zero+(m+n)*(1+nodes successor)+3+nodes top_proof+
 31*S(GroundDegreeTableSize.budget q+GroundDegreeObservationSize.law_budget q*nodes Bottom).
Theorem r3_wires m n:m<>n->exists l,GroundDegreeMarks.labels ε(GroundDegreeObservation.neq m n)l /\
 lambda_max l<=31 /\ volume l<=budget 31(equality_budget m n).
Proof. intro different;apply(closed_wires _ (R3 m n) 15);[unfold GroundDegreeObservation.neq;rewrite same;now apply equality_typed|
 apply upper_eq|unfold GroundDegreeObservation.neq;rewrite same;apply r3_nodes]. Qed.
Print Assumptions r3_wires.
