(** Recover the incoming digit at the actual sum of the supplied heights
    and perform the physical comparison in the funded stage ending there. *)
From Stdlib Require Import List.
From ManuscriptComparisonCases Require CaseContext WindowMove MeasuredPair.
From ManuscriptHeightComparison Require History DepthQuery.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptGeneratedComparison Require SetupQuery Conversion CommonSlot.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagInductionRules.
From ManuscriptUntaggedEquality Require Occurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticTermTowerBounds
 ArithmeticPrefixRules ArithmeticEquality ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation q:=SetupQuery.query.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation prior:=ManuscriptHeightComparison.History.prior.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Lemma digit_at G T b i j x (E:derives G(Eq i j))(D:derives G(digit T b i x)):derives G(digit T b j x).
Proof.
 pose proof(eq_subst G i j(digit(shift_term T)(shift_term b)(Var 0)(shift_term x)))as P.
 unfold inst in P;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!instantiate_shift_term in P;exact(P E D).
Qed.
Definition resources (e:nat->term) tags:=And(Resources.data e)(And(SubjectTags.model(Storage.ceiling(e 0))tags)
 (And(Le(it 768(e 0))(e 3))(Le(it 768(e 0))(e 5)))).
Lemma resources_ren e tags f:rename_formula f(resources e tags)=resources(act f e)(rn f tags).
Proof. unfold resources;cbn[rename_formula];rewrite Resources.data_ren,TagInductionRules.model_ren,
 ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem branch G e tags a r (md:derives G(resources e tags))
 (span:derives G(Le(Conversion.index e r)(e 11)))(history:derives G(prior(q e tags)(e 18)(e 19)r))
 (input:derives G(DepthQuery.inputs(q e tags)a(e 18)(e 19)r)):
 CaseContext.output G e (a 12)(a 7)(a 5)(a 6)(a 8)(a 10).
Proof.
 pose(key:=and_left _ _ _ input). pose(rank:=Add(a 13)(a 14)).
 let rec take i p:=lazymatch i with 0=>constr:(and_left _ _ _ p)|S ?j=>let rest:=constr:(and_right _ _ _ p)in take j rest end in
 let hp:=take 1 input in pose(P:=hp);let hq:=take 2 input in pose(Q:=hq);
 let a:=take 3 input in pose(L:=a);let b:=take 4 input in pose(R:=b);let n:=take 5 input in pose(N:=n);
 let x:=take 6 input in pose(X:=x);let y:=take 7 input in pose(Y:=y).
 pose(end_digit:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _
  (and_right _ _ _(and_right _ _ _(and_right _ _ _ input)))))))).
 assert(index:derives G(Eq(Conversion.index e r)(Conversion.index e rank))).
 { apply addition_right,multiplication_right,successor,symmetry,key. }
 pose(paid:=left_equality _ _ _ _ index span).
 pose(end_mark:=digit_at _ _ _ _ _ _ index end_digit).
 assert(ih:derives G(prior(q e tags)(e 18)(e 19)rank))by exact(ArithmeticPrefixRules.restrict _ _ _ _ history(right_equality _ _ _ _ key(reflexive G rank))).
 eapply(CommonSlot.open_slot G(q e tags)(e 11)rank(a 12)_ (Resources.tower _ _ (and_left _ _ _ md))paid end_mark).
 intros J f z m mark fits fee;rewrite WindowMove.output_ren.
 pose proof(m _ md)as data;rewrite resources_ren in data.
 pose proof(m _ ih)as old;rewrite WindowMove.prior_ren in old.
 pose proof(m _ P)as hp;pose proof(m _ Q)as hq;unfold Depth.tree in hp,hq;rewrite DepthView.row_ren in hp,hq.
 pose proof(m _ N)as current;rewrite fact_rename in current.
 apply(MeasuredPair.compare J(act f e)(rn f tags)(rn f(a 13))(rn f(a 14))z(rn f(a 12))(rn f(a 0))(rn f(a 1))
  (rn f(a 2))(rn f(a 3))(rn f(a 4))(rn f(a 5))(rn f(a 6))(rn f(a 8))(rn f(a 9))(rn f(a 10))(rn f(a 11))(rn f(a 7))).
 - constructor;[exact(and_left _ _ _ data)|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ data)))|
   exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ data)))|exact fits|exact mark|exact fee|exact old].
 - exact(and_left _ _ _(and_right _ _ _ data)).
 - exact current.
 - exact hp.
 - exact hq.
 - exact(MeasuredPair.original_move _ _ _ e _ _ _ _ _ m L).
 - exact(MeasuredPair.original_move _ _ _ e _ _ _ _ _ m R).
 - exact(MeasuredPair.tag_move _ _ _ e _ _ _ _ m X).
 - exact(MeasuredPair.tag_move _ _ _ e _ _ _ _ m Y).
Qed.
Lemma inputs_ext e d a V H r (E:forall i,e i=d i):
 DepthQuery.inputs e a V H r=DepthQuery.inputs d a V H r.
Proof. unfold DepthQuery.inputs;repeat rewrite E;reflexivity. Qed.
Theorem at_rank G e tags r (md:derives G(resources e tags))(span:derives G(Le(Conversion.index e r)(e 11)))
 (history:derives G(prior(q e tags)(e 18)(e 19)r)):derives G(DepthQuery.level(q e tags)(e 18)(e 19)r).
Proof.
 apply DepthQuery.introduce;intros J f a m input.
 pose proof(m _ md)as V;rewrite resources_ren in V.
 pose proof(m _ span)as B;cbn[rename_formula]in B;rewrite Conversion.index_ren in B.
 pose proof(m _ history)as P;rewrite WindowMove.prior_ren in P.
 erewrite (inputs_ext _ (q(act f e)(rn f tags)))in input by apply WindowMove.query_ren.
 unfold ComparisonQuery.output.
 erewrite (Occurrence.packet_ext _ (Occurrence.sites(act f e))) by (intro i;exact(WindowMove.query_ren e tags f (8+i))).
 exact(branch J(act f e)(rn f tags)a(rn f r)V B P input).
Qed.
Print Assumptions at_rank.
