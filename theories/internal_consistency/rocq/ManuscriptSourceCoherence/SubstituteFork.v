(** A single structural substitution step. The value at the next binder
    comes from its original Shift and is shared with the recursive call. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require Import UntaggedView UntaggedNodes SubstituteView SubstituteState
 SubstituteChildren SubstituteInduction SubstituteLink SubstituteNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation kind:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation link:=ArithmeticSubstitutionBinaryConstructors.link.
Lemma old_ren e k v x y f:rename_formula f(old e k v x y)=old(act f e)(rn f k)(rn f v)(rn f x)(rn f y).
Proof. apply SubstituteView.graph_ren. Qed.
Lemma prior_ren e parent f:rename_formula f(prior e parent)=prior(act f e)(rn f parent).
Proof. apply past_ren. Qed.
Local Ltac carry m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Lemma at_nodes G e parent q k u w v w' l r l' r' t z (F:derives G(models e))(P:derives G(prior e parent))
 (D1:derives G(Le(Succ l)parent))(D2:derives G(Le(Succ r)parent))
 (L:derives G(old e k u l l'))(R:derives G(old e(next q k)w r r'))
 (U:derives G(tag e u v))(W:derives G(tag e w w'))(C:derives G(code e v))(C':derives G(code e w'))
 (edge:derives G(link q(e 7)(Succ(e 6))v w'))
 (B:derives G(tag e(binary(kind q)l r)t))(Y:derives G(tag e(binary(kind q)l' r')z)):
 derives G(output e k v t z).
Proof.
 eapply(open_nodes _ _ _ _ _ _ _ _ _ _ F B Y);intros J f a b c d m ia ib ic id E E'.
 pose proof(m _ F)as F';rewrite models_ren in F'. pose proof(m _ P)as P';rewrite prior_ren in P'.
 pose proof(m _ L)as L';rewrite old_ren in L'. pose proof(m _ R)as R';rewrite old_ren,ArithmeticBinaryConstructors.next_rename in R'.
 pose proof(m _ U)as u';rewrite tag_ren in u'. pose proof(m _ W)as w0;rewrite tag_ren in w0.
 pose proof(m _ C)as C0;rewrite code_ren in C0. pose proof(m _ C')as C1;rewrite code_ren in C1.
 pose(lsub:=child _ _ _ _ _ _ _ _ _ _ F' P' (m _ D1)L' u' ia ic C0).
 pose(rsub:=child _ _ _ _ _ _ _ _ _ _ F' P' (m _ D2)R' w0 ib id C1).
 rewrite output_ren;eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact E|exact E'|].
 eapply(SubstituteNodes.joined _ q (UntaggedRows.width(rn f(e 1))) _ _ _ _ (rn f w')).
 - change(derives J(model(act f e 6)(act f e 7)(Succ(act f e 6))));get_field F'.
 - exact(room _ _ F').
 - exact(fits _ (act f e) _ (Payment.within _ _ _ _ _ 0 L')).
 - exact(Payment.within _ _ _ _ _ 1 u').
 - eapply left_equality;[apply symmetry;exact E|].
   pose proof(m _ B)as B';rewrite tag_ren in B';exact(Payment.within _ _ _ _ _ 1 B').
 - eapply left_equality;[apply symmetry;exact E'|].
   pose proof(m _ Y)as Y';rewrite tag_ren in Y';exact(Payment.within _ _ _ _ _ 1 Y').
 - exact C0.
 - carry m edge ArithmeticSubstitutionBinaryConstructors.link_rename.
 - exact lsub.
 - exact rsub.
Qed.
Theorem at_link G e parent q k u w v l r l' r' t z (F:derives G(models e))(P:derives G(prior e parent))
 (D1:derives G(Le(Succ l)parent))(D2:derives G(Le(Succ r)parent))
 (L:derives G(old e k u l l'))(R:derives G(old e(next q k)w r r'))
 (U:derives G(tag e u v))(C:derives G(code e v))(edge:derives G(link q(e 2)(Succ(e 1))u w))
 (B:derives G(tag e(binary(kind q)l r)t))(Y:derives G(tag e(binary(kind q)l' r')z)):
 derives G(output e k v t z).
Proof.
 eapply(SubstituteLink.obtain _ _ _ _ _ _ _ F U C edge);intros J f w' m label guard lifted.
 rewrite output_ren;eapply(at_nodes _ (act f e)(rn f parent)q _ (rn f u)(rn f w)_ w' (rn f l)(rn f r)(rn f l')(rn f r')).
 - carry m F models_ren.
 - carry m P prior_ren.
 - exact(m _ D1).
 - exact(m _ D2).
 - carry m L old_ren.
 - pose proof(m _ R)as h;rewrite old_ren,ArithmeticBinaryConstructors.next_rename in h;exact h.
 - carry m U tag_ren.
 - exact label.
 - carry m C code_ren.
 - exact guard.
 - exact lifted.
 - pose proof(m _ B)as h;rewrite tag_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ Y)as h;rewrite tag_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Print Assumptions at_link.
