(** Rebuild the height row for a written rule from bounds on its actual
    children. The children need not use the same height. *)
From Stdlib Require Import List.
From ManuscriptFormationHeight Require Import Depth DepthView.
From ManuscriptArithmeticPass Require LinkLeaves Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.

Lemma left_bound G x y b (bound:derives G(Le(pair_term x y)b)):derives G(Le x b).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact bound]. Qed.
Lemma right_bound G x y b (bound:derives G(Le(pair_term x y)b)):derives G(Le y b).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bound]. Qed.

Lemma cons_row G V H p ps h k b (M:derives G(Depth.model V H))
 (room:derives G(Le(Workspace.price b)V))(fits:derives G(Le(pair_term p ps)b))
 (height:derives G(Le h b))(lt:derives G(Le(Succ k)h))
 (head:derives G(tree V H p k))(tail:derives G(forest V H ps h)):
 derives G(forest V H(pair_term p ps)h).
Proof.
 apply(Depth.install _ _ _ Depth.cons (LinkLeaves.regs[p;ps;h;k]) b M).
 - apply LinkLeaves.bounded_regs;repeat split.
   + exact(left_bound _ _ _ _ fits).
   + exact(right_bound _ _ _ _ fits).
   + exact height.
   + exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ lt)height).
 - exact room.
 - exact(head,(tail,tt)).
 - exact lt.
Qed.

Lemma cons_below G V H p ps h b (M:derives G(Depth.model V H))
 (room:derives G(Le(Workspace.price b)V))(fits:derives G(Le(pair_term p ps)b))
 (height:derives G(Le h b))(head:derives G(below V H p h))(tail:derives G(forest V H ps h)):
 derives G(forest V H(pair_term p ps)h).
Proof.
 eapply ex_elim;[exact head|].
 match goal with |- derives ?J _ =>
   assert(move:mv G J S) by (intros A a;apply under,renaming,a)
 end.
 unfold shift_formula,forest;rewrite row_ren,ArithmeticCallSyntax.pair_rename.
 pose proof(move _ M)as m;rewrite Depth.model_ren in m.
 pose proof(move _ fits)as fit;cbn[rename_formula]in fit;rewrite ArithmeticCallSyntax.pair_rename in fit.
 pose proof(move _ room)as r;unfold Workspace.price in r;cbn[rename_formula]in r;
 rewrite ArithmeticTermTowerBounds.iterate_rename in r.
 pose proof(move _ tail)as t;unfold forest in t;rewrite row_ren in t.
 eapply(cons_row _ _ _ _ _ _ (Var 0) _ m r fit (move _ height));
 [eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|exact t].
Qed.

Theorem list_rows G V H ps h b (M:derives G(Depth.model V H))
 (room:derives G(Le(Workspace.price b)V))(height:derives G(Le h b))
 (fits:derives G(Le(codes ps)b))
 (kids:forall i p,nth_error ps i=Some p->derives G(below V H p h)):
 derives G(forest V H(codes ps)h).
Proof.
 revert fits kids;induction ps as [|p ps ih];intros fits kids.
 - apply(Depth.install _ _ _ Depth.empty (LinkLeaves.regs[h]) b M).
   + apply LinkLeaves.bounded_regs;exact(height,tt).
   + exact room.
   + exact tt.
   + apply eq_reflexivity.
 - eapply(cons_below _ _ _ _ _ _ _ M room fits height (kids 0 p eq_refl)).
   apply ih;[exact(right_bound _ _ _ _ fits)|exact(fun i=>kids(S i))].
Qed.

Theorem node G V H j r ps h b (M:derives G(Depth.model V H))
 (space:derives G(Le(Workspace.price b)V))(height:derives G(Le h b))
 (fits:derives G(Le(pair_term j(pair_term r(codes ps)))b))
 (kids:forall i p,nth_error ps i=Some p->derives G(below V H p h)):
 derives G(tree V H(pair_term j(pair_term r(codes ps)))h).
Proof.
 pose(rest:=right_bound _ _ _ _ fits).
 pose(listfit:=right_bound _ _ _ _ rest).
 apply(Depth.install _ _ _ Depth.node (LinkLeaves.regs[j;r;codes ps;h]) b M).
 - apply LinkLeaves.bounded_regs;exact(left_bound _ _ _ _ fits,(left_bound _ _ _ _ rest,(listfit,(height,tt)))).
 - exact space.
 - exact(list_rows _ _ _ _ _ _ M space height listfit kids,tt).
 - apply eq_reflexivity.
Qed.
Print Assumptions node.
