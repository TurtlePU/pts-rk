(** Recover the exact translated children, their six-rule erasures, and
    the scopes visible in a lambda or application erasure. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptSourceCoherence Require Import Untagged UntaggedNodes UntaggedView.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition mode (app:bool):=if app then ArithmeticBinaryConstructors.AppNode else ArithmeticBinaryConstructors.LamNode.
Definition node app:=binary(ArithmeticBinaryConstructors.tag(mode app)).
Definition left (app:bool)x:=if app then x else TypingProgram.dummy.
Definition depth app:=ArithmeticBinaryConstructors.next(mode app).
Lemma erased G e (app:bool) n l r y Z (F:derives G(tables e))
 (T:derives G(erases(e 4)(e 5)n(node app l r)y))(S:derives G(fact(e 3)(Succ(e 2))Scope[n;y]))
 (use:forall J f a b,mv G J f->derives J(erases(rn f(e 4))(rn f(e 5))(rn f n)(rn f l)a)->
 derives J(erases(rn f(e 4))(rn f(e 5))(depth app(rn f n))(rn f r)b)->
 derives J(fact(rn f(e 3))(Succ(rn f(e 2)))Scope[rn f n;left app a])->
 derives J(fact(rn f(e 3))(Succ(rn f(e 2)))Scope[depth app(rn f n);b])->
 derives J(Eq(node app(left app a)b)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(k:=if app then eapp else elam);pose(reg:=fun i=>nth i[Zero;l;r]Zero).
 assert(full_row:derives G(erases(e 4)(e 5)n(full k reg)y))by(destruct app;exact T).
 eapply(inspect_shape _ _ _ _ _ _ k reg _ _ (and_right _ _ _ (and_right _ _ _ F)) full_row);
 intros J f v m N E O [C _].
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ F)))as raw;rewrite model_rename in raw.
 pose proof(m _ S)as scope;rewrite fact_rename in scope.
 destruct app.
 - pose(sc:=ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.AppNode (rn f(e 2))(rn f(e 3))(rn f n)(v 3)(v 4)raw
    (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ O)scope)).
   exact(use J f (v 3)(v 4)m
    (transport_input _ _ _ _ _ _ _ _ N (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ E)(C 0 _ _ eq_refl))
    (transport_input _ _ _ _ _ _ _ _ N (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ E)(C 1 _ _ eq_refl))
    (and_left _ _ _ sc)(and_right _ _ _ sc)O).
 - pose(sc:=ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.LamNode (rn f(e 2))(rn f(e 3))(rn f n)TypingProgram.dummy(v 4)raw
    (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ O)scope)).
   exact(use J f (v 3)(v 4)m
    (transport_input _ _ _ _ _ _ _ _ N (ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ E)(C 0 _ _ eq_refl))
    (transport_input _ _ _ _ _ _ _ _ (successor _ _ _ N)(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ E)(C 1 _ _ eq_refl))
    (and_left _ _ _ sc)(and_right _ _ _ sc)O).
Qed.
Theorem components G e (app:bool) n x y v t Z (M:derives G(tables e))(H:derives G(site e n(node app x y)v t))
 (use:forall J f l r a b,mv G J f->derives J(Untagged.row(rn f(e 0))(rn f(e 1))(rn f x)l)->
 derives J(erases(rn f(e 4))(rn f(e 5))(rn f n)l a)->
 derives J(fact(rn f(e 3))(Succ(rn f(e 2)))Scope[rn f n;left app a])->
 derives J(site(act f e)(depth app(rn f n))(rn f y)r b)->derives J(Eq(node app(left app a)b)(rn f t))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(binary_node _ _ _ (mode app) x y _ _ (and_left _ _ _ M)(and_left _ _ _ H));intros I f l r m L R E.
 pose proof(m _ M)as F;rewrite tables_ren in F. pose proof(m _ H)as h;rewrite site_ren in h.
 pose(P:=and_left _ _ _ (and_right _ _ _ h));pose(S:=and_right _ _ _ (and_right _ _ _ h)).
 assert(T:derives I(erases(act f e 4)(act f e 5)(rn f n)(node app l r)(rn f t))).
 { eapply transport_input;[apply eq_reflexivity|apply symmetry;destruct app;exact E|exact P]. }
 eapply(erased _ _ app _ l r _ _ F T S);intros J g a b mv A B sc1 sc2 O.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (rn g l)(rn g r)a b).
 - intros V D;pose proof(mv _ (m _ D))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - pose proof(mv _ L)as z;rewrite row_ren,!rename_term_comp in z;exact z.
 - unfold act in A;rewrite !rename_term_comp in A;exact A.
 - unfold act in sc1;rewrite !rename_term_comp in sc1;exact sc1.
 - unfold act in B,sc2;rewrite !rename_term_comp in B,sc2.
   apply and_intro;[pose proof(mv _ R)as z;rewrite row_ren,!rename_term_comp in z;exact z|apply and_intro;assumption].
 - rewrite rename_term_comp in O;exact O.
Qed.
Print Assumptions components.
