(** Recover both induction measures for the very same literal child. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require Measured Resources AtHeight Premise.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptUntaggedEquality Require OccurrenceRows PhysicalPremise.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction
 ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticTypedSourceApplicationRules ArithmeticEquality ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Theorem child G e c j r cs js i d D x y A n h z
 (member:nth_error js i=Some(ej d D x y A))(slot:AtHeight.slot G e h z)
 (shape:derives G(Eq(pair_term j(pair_term r cs))c))
 (children:derives G(fact(e 1)(Succ(e 0))Children[cs;codes js]))
 (tree_depth:derives G(Depth.tree(e 18)(e 19)c h))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (prior_rows:derives G(ArithmeticInductionSyntax.before(property Measured.invariant e)c)):
 derives G(OccurrenceRows.packet e z n x y).
Proof.
 pose(state:=AtHeight.resources _ _ _ _ slot).
 eapply(TagInductionChildren.open_list _ G(e 0)(e 1) cs js _ eq_refl (Resources.original _ _ state)children).
 intros J f move ps len eqps rows. rewrite PhysicalPremise.packet_ren.
 assert(idx:i<length js)by(apply nth_error_Some;rewrite member;discriminate).
 pose(p:=nth i ps Zero).
 pose proof(rows i idx)as src. apply(nth_error_nth _ _ Zero)in member.
 rewrite member,ArithmeticTypedSourceApplicationRules.ej_rename in src.
 pose proof(move _ shape)as eqc;cbn[rename_formula]in eqc;rewrite !ArithmeticCallSyntax.pair_rename in eqc.
 assert(root:derives J(Eq(pair_term(rn f j)(pair_term(rn f r)(codes ps)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact eqc].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqps]. }
 assert(lt:derives J(Le(Succ p)(rn f c))).
 { eapply right_equality;[exact root|]. eapply transitive.
   - apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component.
   - eapply transitive;[apply ArithmeticPairDeductions.right_bound|].
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 pose proof(move _ prior_rows)as past;rewrite ArithmeticInductionSyntax.before_rename,property_rename in past.
 pose proof(prior _ Measured.invariant (acted f e) _ p _ past lt src)as I;rewrite Measured.at_proof in I.
 pose proof(move _ tree_depth)as whole;unfold Depth.tree in whole;rewrite DepthView.row_ren in whole.
 pose(sl:=Premise.move_slot _ _ _ _ _ _ move slot).
 pose(mdl:=Resources.depth _ _ (AtHeight.resources _ _ _ _ sl)).
 pose(listed:=DepthView.forest_of_node _ _ _ _ _ _ _ mdl
  (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ root)(eq_reflexivity _ _)whole)).
 assert(at_i:nth_error ps i=Some p)by(apply nth_error_nth';lia).
 pose proof(move _ num)as N;rewrite fact_rename in N.
 eapply(Premise.from_below _ (act f e)p (rn f h) _ _ _ _ _ (rn f n)(rn f z) sl);
 [exact(DepthView.child _ _ _ _ _ _ _ at_i mdl listed)|exact src|exact N|exact I].
Qed.
Print Assumptions child.

Theorem positive G W R V H c j r cs a rest h (raw:derives G(model W R(Succ W)))
 (M:derives G(Depth.model V H))(root:derives G(Eq(pair_term j(pair_term r cs))c))
 (height:derives G(Depth.tree V H c h))(children:derives G(fact R(Succ W)Children[cs;codes(a::rest)])):
 derives G(Le(Succ Zero)h).
Proof.
 pose(forest:=DepthView.forest_of_node _ _ _ _ _ _ _ M
  (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ root)(eq_reflexivity _ _)height)).
 eapply(TagInductionChildren.head _ _ _ _ _ _ _ raw children).
 intros J f move p tail shape _ _. pose proof(move _ M)as m;rewrite Depth.model_ren in m.
 pose proof(move _ forest)as fr;unfold Depth.forest in fr;rewrite DepthView.row_ren in fr.
 pose(parts:=DepthView.children_of_cons J _ _ p tail _ m
   (two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ shape)(eq_reflexivity _ _)fr)).
 eapply ex_elim;[exact(and_left _ _ _ parts)|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply and_left;eapply and_right;apply here.
Qed.
Print Assumptions positive.
