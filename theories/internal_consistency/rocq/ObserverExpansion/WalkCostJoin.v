(** Add the charges of two disjoint visits to the threaded accumulator. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkAccounts.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma append_charge G m mid last l r (A:derives G(Le mid(Add m r)))(B:derives G(Le last(Add mid l))):
 derives G(Le last(Add m(Add l r))).
Proof. eapply transitive;[exact B|];eapply right_equality;
 [eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|apply addition_right,ArithmeticAdditionOrder.commutative]|
 apply ArithmeticAdditionOrder.left_monotone,A]. Qed.
Lemma widen G m v r k (H:derives G(Le v(Add m r)))(B:derives G(Le r k)):derives G(Le v(Add m k)).
Proof. eapply transitive;[exact H|apply ArithmeticAdditionOrder.right_monotone,B]. Qed.
Lemma regroup G U K b q e ys es p k m j p' k' (P:derives G(Eq p p'))(C:derives G(Eq k k'))
 (H:derives G(out U K b q e ys es p k m j)):derives G(out U K b q e ys es p' k' m j).
Proof.
 pose proof(eq_subst G p p' (out(shift_term U)(shift_term K)b(shift_term q)(shift_term e)(shift_term ys)(shift_term es)
 (Var 0)(shift_term k)(shift_term m)(shift_term j))) as a.
 pose proof(eq_subst G k k' (out(shift_term U)(shift_term K)b(shift_term q)(shift_term e)(shift_term ys)(shift_term es)
 (shift_term p')(Var 0)(shift_term m)(shift_term j))) as c.
 unfold inst in a,c;rewrite !out_sub,!instantiate_shift_term in a,c;exact(c C (a P H)). Qed.
Lemma keep G U K b q d xs ds:derives G(fn U K b q d xs ds xs ds d).
Proof. apply start;intros J f p k m j move D B;eapply pack;[exact D|exact B|apply reflexive|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma compose G U K q d e s c v xs ds mid paid ys es p k a l m j Z
 (left:derives G(fn U K true q d mid paid ys es e))(right:derives G(fn U K false s c xs ds mid paid v))
 (X:derives G(cost U K true q d p k))(Y:derives G(cost U K false s c a l))(B:derives G(cost U K false xs ds m j))
 (use:forall J f h g n t,mv G J f->derives J(cost(rn f U)(rn f K)true(rn f q)(rn f e)(rn f p)h)->
 derives J(cost(rn f U)(rn f K)false(rn f s)(rn f v)(rn f a)g)->derives J(cost(rn f U)(rn f K)false(rn f ys)(rn f es)n t)->
 derives J(Le h(rn f k))->derives J(Le g(rn f l))->derives J(Le n(Add(rn f m)(Add(rn f k)(rn f l))))->
 derives J(Le t(Add(rn f j)(Add(rn f k)(rn f l))))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose proof(receive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ right Y B) as R.
 eapply(open_out _ _ _ _ _ _ _ _ _ _ _ _ _ R);intros J f g n t move RY RB gh nmid tmid.
 pose proof(move _ left) as L;rewrite fn_ren in L;pose proof(move _ X) as LX;rewrite cost_ren in LX.
 pose proof(receive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L LX RB) as F.
 eapply(open_out _ _ _ _ _ _ _ _ _ _ _ _ _ F);intros N w h last total more LY LB hh nend tend.
 pose proof(more _ RY) as R';rewrite cost_ren in R'.
 pose proof(more _ gh) as g';pose proof(more _ nmid) as nm;pose proof(more _ tmid) as tm.
 cbn [rename_formula rename_term] in g',nm,tm.
 repeat match goal with H:context[rn w (rn f ?x)]|-_=>rewrite (rename_term_comp x w f) in H end.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use N (fun i=>w(f i)) h (rn w g) last total);
 [intros A D;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(more _ (move _ D))|
 exact LY|exact R'|exact LB|exact hh|exact g'|eapply append_charge;eassumption|eapply append_charge;eassumption].
Qed.
