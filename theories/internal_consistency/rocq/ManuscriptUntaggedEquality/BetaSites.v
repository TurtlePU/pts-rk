(** Open the physical application and abstraction on the source side of
    beta. Keep the erased body and operand tied to their own source wires. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptUntaggedEquality Require Import NodePair LogicalCases.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceSix Require SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation dummy:=TypingProgram.dummy.
Definition data e n b u t h v a w:=And(site e(Succ n)b h a)(And(site e n u v w)
 (And(fact(e 3)(Succ(e 2))Scope[n;dummy])(Eq(red dummy a w)t))).
Lemma red_ren A b u f:rn f(red A b u)=red(rn f A)(rn f b)(rn f u).
Proof. unfold SignedRows.redex;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma data_ren e n b u t h v a w f:rename_formula f(data e n b u t h v a w)=
 data(act f e)(rn f n)(rn f b)(rn f u)(rn f t)(rn f h)(rn f v)(rn f a)(rn f w).
Proof. unfold data;cbn[rename_formula];rewrite !site_ren,fact_rename,red_ren;reflexivity. Qed.
Theorem inspect G e n A b u v t Z (F:derives G(tables e))(P:derives G(site e n(red A b u)v t))
 (use:forall J f h v a w,mv G J f->derives J(data(act f e)(rn f n)(rn f b)(rn f u)(rn f t)h v a w)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(NodePair.single G true e n (node false A b)u t v _ F P);intros I f l r a w m D.
 pose proof(m _ F)as T;rewrite tables_ren in T.
 pose proof(and_left _ _ _ D)as fn;change(derives I(site(act f e)(rn f n)(rn f(node false A b))l a))in fn;rewrite node_ren in fn.
 pose proof(and_left _ _ _ (and_right _ _ _ D))as arg.
 change(derives I(site(act f e)(rn f n)(rn f u)r w))in arg.
 pose(shape:=and_right _ _ _ (and_right _ _ _ D)).
 eapply(NodePair.single I false (act f e)(rn f n)(rn f A)(rn f b)a l _ T fn);intros J g ll rr aa bb k L.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(k _ arg)as q;rewrite site_ren in q.
 pose proof(k _ shape)as ap;cbn[rename_formula]in ap;rewrite node_ren in ap.
 pose(body:=and_left _ _ _ (and_right _ _ _ L));pose(shell:=and_right _ _ _ (and_right _ _ _ L)).
 apply(use _ _ rr(rn g r)bb(rn g w)).
 - intros s h;pose proof(k _ (m _ h))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - unfold data;apply and_intro;[unfold site,act in body|-*;rewrite !rename_term_comp in body;exact body|].
   apply and_intro;[unfold site,act in q|-*;rewrite !rename_term_comp in q;exact q|].
   apply and_intro;[pose proof(and_left _ _ _ L)as s;unfold first_site,act in s|-*;rewrite !rename_term_comp in s;exact s|].
   rewrite rename_term_comp in ap. eapply transitivity;[|exact ap].
   apply ArithmeticBinaryConstructors.binary_equal;[exact shell|apply eq_reflexivity].
Qed.
Definition room V:=ArithmeticTermTowerBounds.iterate 512 V.
Lemma funded G V n b u y (N:derives G(Le n V))(B:derives G(Le b V))(U:derives G(Le u V))(Y:derives G(Le y V)):
 derives G(Le(SignedRows.beta_cost n dummy b u y)(room V)).
Proof.
 pose(p:=SignedRows.regs[n;b;u;y]).
 pose(t:=SignedRows.beta_cost(Var 0)dummy(Var 1)(Var 2)(Var 3)).
 change(derives G(Le(subst_term p t)(room V))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
 intros [|[|[|[|i]]]];first[exact N|exact B|exact U|exact Y|destruct i;apply zero].
Qed.
Print Assumptions inspect.
Print Assumptions funded.
