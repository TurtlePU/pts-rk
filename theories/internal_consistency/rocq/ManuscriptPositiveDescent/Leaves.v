From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes CapRaw Variables OperationRows.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From ManuscriptArithmeticDecoration Require SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Lemma payload G tag a t W (E:derives G(Eq t(unary tag a)))(B:derives G(Le t W)):derives G(Le a W).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
 eapply left_equality;[exact E|exact B]]. Qed.
Lemma sort G sub b e j u v a x y (M:derives G(needed e))
 (X:derives G(action sub(e 2)(e 3)j u(unary TSort a)x))(Y:derives G(action sub(e 2)(e 3)j v SubjectTags.zero_sort y)):
 derives G(cap(e 0)(e 1)x y(limit b(e 2)(e 4))(e 4)).
Proof.
 pose(raw:=L _ _ _(R _ _ _ M));pose(s:=sort_value _ _ _ _ _ _ _ _ raw X);pose(h:=sort_value _ _ _ _ _ _ _ _ raw Y).
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ s)(symmetry _ _ _ h)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply Nodes.sort with (R:=e 3);[exact M|apply active_bound;exact(L _ _ _(R _ _ _(R _ _ _ M)))|exact(payload _ _ _ _ _ s(output_bound _ _ _ _ _ _ _ _ X))].
Qed.
Lemma product G sub b e j u v a t x y (M:derives G(needed e))
 (X:derives G(action sub(e 2)(e 3)j u(binary TPi a t)x))(Y:derives G(action sub(e 2)(e 3)j v SubjectTags.zero_sort y)):
 derives G(cap(e 0)(e 1)x y(limit b(e 2)(e 4))(e 4)).
Proof.
 pose(raw:=L _ _ _(R _ _ _ M));pose(h:=sort_value _ _ _ _ _ _ _ _ raw Y).
 eapply(fork _ _ PiNode _ _ _ _ _ _ _ _ raw X);intros J f m l r u' root lk l0 r0;rewrite cap_ren,limit_ren.
 pose proof(m _ M)as md;unfold needed in md;rewrite ready_ren in md.
 pose proof(m _ h)as mark;cbn [rename_formula] in mark;change(derives J(Eq(rn f y)SubjectTags.zero_sort)) in mark.
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ root)(symmetry _ _ _ mark)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply Nodes.product;[exact md|apply active_bound;exact(L _ _ _(R _ _ _(R _ _ _ md)))|exact(output_bound _ _ _ _ _ _ _ _ l0)|exact(output_bound _ _ _ _ _ _ _ _ r0)].
Qed.
Lemma variable G sub b e j u v a x y (M:derives G(needed e))(U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u(unary TVar a)x))(Y:derives G(action sub(e 2)(e 3)j v(unary TVar a)y)):
 derives G(cap(e 0)(e 1)x y(limit b(e 2)(e 4))(e 4)).
Proof.
 eapply(paired_variable _ _ _ _ _ _ _ _ _ _ _ (L _ _ _(R _ _ _ M)) X Y).
 - intros J f m code sx sy;rewrite cap_ren,limit_ren.
   pose proof(m _ M)as md;unfold needed in md;rewrite ready_ren in md.
   eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ sx)(symmetry _ _ _ sy)(eq_reflexivity _ _)(eq_reflexivity _ _)).
   eapply Nodes.var;[exact md|apply active_bound;exact(L _ _ _(R _ _ _(R _ _ _ md)))|].
   exact(payload _ _ _ _ _ sx(m _ (output_bound _ _ _ _ _ _ _ _ X))).
 - intros -> J f m sx sy;rewrite cap_ren,limit_ren.
   pose proof(m _ U)as img;rewrite images_ren in img.
   eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ sx)(symmetry _ _ _ sy)(eq_reflexivity _ _)(eq_reflexivity _ _)).
   destruct b;[exact(L _ _ _ img)|exact(R _ _ _ img)].
Qed.
