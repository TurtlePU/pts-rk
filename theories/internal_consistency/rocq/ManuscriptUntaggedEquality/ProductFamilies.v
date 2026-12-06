(** Congruence of the auxiliary zero-rank products. Both erasures determine
    their own payloads. Source equality supplies exactly the two child paths. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import ProductSites Family.
From ManuscriptUntaggedEquality Require ProductShell Congruence NodePair.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H)in field R].
Lemma at_fields G e p n x y x' y' t t' l r a b u v l' r' a' b' u' v' c d
 (models:derives G(tables e))(supply:ProductShell.supply G p)(include_raw:derives G(Le(e 2)(p 2)))
 (dom:derives G(family e(p 0)(p 1)c n x x'))(cod:derives G(family e(p 0)(p 1)d(Succ n)y y'))
 (L:derives G(fields e n x y t l r a b u v))(R:derives G(fields e n x' y' t' l' r' a' b' u' v')):
 derives G(answer(p 15)(p 16)(Congruence.lambda_bound(p 13))n t t').
Proof.
 pose(ol:=and_left _ _ _ (and_right _ _ _ models));pose(raw:=ProductShell.raw_model G p supply).
 pose(inc:=fun op args=>ArithmeticModelCarrier.original_fact G _ _ _ _ op args include_raw ol raw).
 eapply NodePair.retarget;[|field L|field R].
 eapply(ProductShell.build G p n a b a' b' u v u' v' c d supply).
 1:eapply Family.specialize;[exact dom|field L|field R].
 1:eapply Family.specialize;[exact cod|field L|field R].
 all:apply inc;first[field L|field R].
Qed.
Theorem products G e p n x y x' y' c d (F:derives G(ready e))(supply:ProductShell.supply G p)(grow:derives G(Le(e 2)(p 2)))
 (dom:derives G(family e(p 0)(p 1)c n x x'))(cod:derives G(family e(p 0)(p 1)d(Succ n)y y')):
 derives G(family e(p 15)(p 16)(Congruence.lambda_bound(p 13))n(pi x y)(pi x' y')).
Proof.
 apply Family.introduce;intros I f t a t' a' m L R;rewrite ArithmeticBinaryConstructors.binary_rename in L,R.
 pose proof(m _ F)as FI;rewrite ready_ren in FI.
 eapply(ProductSites.single _ _ _ _ _ _ _ _ FI L);intros J g l r b c0 u v m2 A.
 pose proof(m2 _ FI)as FJ;rewrite ready_ren in FJ. pose proof(m2 _ R)as RJ;rewrite site_ren,ArithmeticBinaryConstructors.binary_rename in RJ.
 eapply(ProductSites.single _ _ _ _ _ _ _ _ FJ RJ);intros K h l' r' b' c' u' v' m3 B.
 pose proof(m3 _ A)as A';rewrite fields_ren in A'.
 pose(push:=fun T (proof:derives G T)=>m3 _ (m2 _ (m _ proof))).
 pose proof(push _ dom)as X;pose proof(push _ cod)as Y;rewrite !family_ren in X,Y.
 pose proof(push _ (and_left _ _ _ F))as M;rewrite !tables_ren in M.
 pose(pay:=ProductShell.move_supply _ _ _ _ m3(ProductShell.move_supply _ _ _ _ m2(ProductShell.move_supply _ _ _ _ m supply))).
 rewrite !answer_ren,!Congruence.lambda_bound_ren.
 exact(at_fields K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M pay(push _ grow)X Y A' B).
Qed.
Print Assumptions products.
