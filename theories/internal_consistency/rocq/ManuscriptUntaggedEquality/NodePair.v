(** Read the two ends of an application or abstraction in independent
    erasure rows. Lambda annotations erase to the same scoped dummy. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Export NodeSites Family.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition first_site (app:bool) e n x l a:=
 if app then site e n x l a else fact(e 3)(Succ(e 2))Scope[n;TypingProgram.dummy].
Definition parts app e n x y t l r a b:=
 And (first_site app e n x l a)
 (And(site e (depth app n)y r b)(Eq(node app(left app a)b)t)).
Lemma node_ren app x y f:rn f(node app x y)=node app(rn f x)(rn f y).
Proof. apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma parts_ren app e n x y t l r a b f:rename_formula f(parts app e n x y t l r a b)=
 parts app(act f e)(rn f n)(rn f x)(rn f y)(rn f t)(rn f l)(rn f r)(rn f a)(rn f b).
Proof. destruct app;unfold parts,first_site;cbn[rename_formula];rewrite ?fact_rename,!site_ren,node_ren;reflexivity. Qed.
Lemma single G app e n x y t v Z (M:derives G(tables e))(P:derives G(site e n(node app x y)v t))
 (use:forall J f l r a b,mv G J f->derives J(parts app(act f e)(rn f n)(rn f x)(rn f y)(rn f t)l r a b)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(components _ _ app _ _ _ _ _ _ M P);intros J f l r a b m L E S R O.
 apply(use J f l r a b m),and_intro.
 - destruct app;[apply and_intro;[exact L|apply and_intro;assumption]|exact S].
 - apply and_intro;assumption.
Qed.
Theorem both G app e n x y x' y' v t v' t' Z (M:derives G(tables e))
 (P:derives G(site e n(node app x y)v t))(Q:derives G(site e n(node app x' y')v' t'))
 (use:forall J f l r a b l' r' a' b',mv G J f->
 derives J(parts app(act f e)(rn f n)(rn f x)(rn f y)(rn f t)l r a b)->
 derives J(parts app(act f e)(rn f n)(rn f x')(rn f y')(rn f t')l' r' a' b')->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(single _ app _ _ _ _ _ _ _ M P);intros I f l r a b m A.
 pose proof(m _ M)as F;rewrite tables_ren in F. pose proof(m _ Q)as B;rewrite site_ren,node_ren in B.
 eapply(single _ app _ _ _ _ _ _ _ F B);intros J g l' r' a' b' u B'.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (rn g l)(rn g r)(rn g a)(rn g b) l' r' a' b').
 - intros V D;pose proof(u _ (m _ D))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - pose proof(u _ A)as q;rewrite parts_ren in q;unfold parts,first_site,site,act in *;rewrite !rename_term_comp in q;exact q.
 - unfold parts,first_site,site,act in *;rewrite !rename_term_comp in B';exact B'.
Qed.
Lemma introduce_nodes G app e V H z n x y x' y' (M:derives G(tables e))
 (use:forall J f t t' l r a b l' r' a' b',mv G J f->
 derives J(parts app(act f e)(rn f n)(rn f x)(rn f y)t l r a b)->
 derives J(parts app(act f e)(rn f n)(rn f x')(rn f y')t' l' r' a' b')->
 derives J(answer(rn f V)(rn f H)(rn f z)(rn f n)t t')):
 derives G(family e V H z n(node app x y)(node app x' y')).
Proof.
 apply Family.introduce;intros I f v t v' t' m L R;rewrite !node_ren in L,R.
 pose proof(m _ M)as F;rewrite tables_ren in F.
 eapply(both _ app _ _ _ _ _ _ _ _ _ _ _ F L R);intros J g l r a b l' r' a' b' h P Q.
 rewrite answer_ren,!rename_term_comp.
 apply(use _ _ _ _ l r a b l' r' a' b').
 - intros A D;pose proof(h _ (m _ D))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - unfold parts,first_site,site,act in *;rewrite !rename_term_comp in P;exact P.
 - unfold parts,first_site,site,act in *;rewrite !rename_term_comp in Q;exact Q.
Qed.
Lemma retarget G V H B n x y x' y' (P:derives G(answer V H B n x y))(L:derives G(Eq x x'))(R:derives G(Eq y y')):
 derives G(answer V H B n x' y').
Proof.
 eapply take;[exact P|];intros J f p m cap row;rewrite answer_ren.
 eapply put;[exact cap|]. eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(m _ L)|exact(m _ R)|exact row].
Qed.
Print Assumptions both.
