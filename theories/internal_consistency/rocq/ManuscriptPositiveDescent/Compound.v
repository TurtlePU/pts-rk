From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import Nodes CapRaw Wires OperationRows.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Workspace GradeDispatch.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Ltac enter m M I U:=pose proof(m _ M)as md;unfold needed in md;rewrite ready_ren in md;
 pose proof(m _ I)as ih;rewrite past_ren in ih;
 pose proof(m _ U)as img;rewrite images_ren in img.
Local Ltac carry m C:=let p:=fresh "old" in pose proof(m _ C)as p;rewrite cap_ren in p;exact p.
Local Ltac output x:=exact(output_bound _ _ _ _ _ _ _ _ x).
Local Ltac room M b:=exact(active_bound _ b _ _ (L _ _ _(R _ _ _(R _ _ _ M)))).
Lemma app G sub b (lifted:raised_images sub) e root j u v a t h l x y w
 (M:derives G(needed e))(I:derives G(past(both 7(schema sub))e root))
 (A:derives G(Le(Succ a)root))(B:derives G(Le(Succ t)root))
 (C:derives G(cap(e 0)(e 1)a h(e 4)(e 4)))(D:derives G(cap(e 0)(e 1)t l w(e 4)))
 (U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u(binary TApp a t)x))(Y:derives G(action sub(e 2)(e 3)j v(binary TApp h l)y)):
 derives G(cap(e 0)(e 1)x y(limit b(e 2)(e 4))(e 4)).
Proof.
 eapply(Wires.pair _ _ AppNode _ _ _ _ _ _ _ _ _ _ _ _ (L _ _ _(R _ _ _ M)) X Y).
 intros J f m a' t' h' l' u' v' left right;enter m M I U.
 rewrite cap_ren,limit_ren.
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _(head left))(symmetry _ _ _(head right))(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply Nodes.application;[exact md|room md b|output (Wires.left left)|output (Wires.right left)|output (Wires.left right)|output (Wires.right right)| |].
 - eapply(OperationRows.child J sub true (act f e));[exact md|exact ih|exact(m _ A)|carry m C|apply reflexive|exact img|exact(Wires.left left)|exact(Wires.left right)].
 - eapply(OperationRows.child J sub false (act f e));[exact md|exact ih|exact(m _ B)|carry m D|apply eq_reflexivity| |exact(Wires.right left)|exact(Wires.right right)].
   exact(lifted _ _ _ _ _ _ _ _ _ _ _ md img (raised left)(raised right)).
Qed.
Lemma lam G sub b (lifted:raised_images sub) e root j u v a t ca cb h x y w i d rank
 (M:derives G(needed e))(I:derives G(past(both 7(schema sub))e root))
 (B:derives G(Le(Succ t)root))(C:derives G(cap(e 0)(e 1)t h w(e 4)))
 (N:derives G(numbers(e 2)(e 3)ca cb i d rank))(guard:derives G(Le rank(limit b(e 2)(e 4))))
 (U:derives G(images sub(e 0)(e 1)(e 2)(e 4)u v))
 (X:derives G(action sub(e 2)(e 3)j u(binary TLam a t)x))
 (Y:derives G(action sub(e 2)(e 3)j v(binary TLam(SubjectTags.grades ca cb)h)y)):
 derives G(cap(e 0)(e 1)x y(limit b(e 2)(e 4))(e 4)).
Proof.
 eapply(Wires.pair _ _ LamNode _ _ _ _ _ _ _ _ _ _ _ _ (L _ _ _(R _ _ _ M)) X Y).
 intros J f m a' t' h' l' u' v' left right;enter m M I U.
 pose proof(Wires.left right)as gr;rewrite GradeDispatch.tag_ren in gr.
 pose(tag:=tags _ _ _ _ _ _ _ _ _ (L _ _ _(R _ _ _ md)) gr).
 rewrite cap_ren,limit_ren.
 assert(label:derives J(Eq(binary TLam(SubjectTags.grades(rn f ca)(rn f cb))l')(rn f y))).
 { eapply transitivity;[apply binary_equal;[apply symmetry;exact tag|apply eq_reflexivity]|apply symmetry;exact(head right)]. }
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _(head left))label(eq_reflexivity _ _)(eq_reflexivity _ _)).
 eapply Nodes.lambda;[exact md|room md b|output (Wires.left left)|output (Wires.right left)|output (Wires.right right)| | |].
 - pose proof(m _ N)as num;rewrite numbers_ren in num;exact num.
 - pose proof(m _ guard)as cap;cbn [rename_formula] in cap;rewrite limit_ren in cap;exact cap.
 - eapply(OperationRows.child J sub false (act f e));[exact md|exact ih|exact(m _ B)|carry m C|apply eq_reflexivity| |exact(Wires.right left)|exact(Wires.right right)].
   exact(lifted _ _ _ _ _ _ _ _ _ _ _ md img (raised left)(raised right)).
Qed.
