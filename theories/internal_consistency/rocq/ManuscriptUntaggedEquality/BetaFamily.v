(** For selected source and target erasures the only missing raw fact is
    the substitution on the three erased terms. Store it as a real signed
    reduction for every pair of selected endpoints. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require BetaRealization BetaSites.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation red:=SignedRows.redex.
Definition erasure G e n b u y U P := forall J f h v l a w r, mv G J f ->
 derives J(site(act f e)(Succ(rn f n))(rn f b)h a) ->
 derives J(site(act f e)(rn f n)(rn f u)v w) ->
 derives J(site(act f e)(rn f n)(rn f y)l r) ->
 derives J(fact(rn f P)(Succ(rn f U))Substitute[Zero;w;a;r]).

Theorem realize G e U P V H n A b u y (src:derives G(tables e))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model V P(Succ U)H))
 (inc:derives G(Le(e 2)U))(priced:derives G(Le(BetaSites.room U)V))
 (rows:erasure G e n b u y U P) : derives G(family e V H V n (red A b u) y).
Proof.
 apply Family.introduce;intros I f s t l r m left right.
 rewrite BetaSites.red_ren in left.
 pose proof(m _ src)as base;rewrite tables_ren in base.
 eapply BetaSites.inspect;[exact base|exact left|]. intros J g h v a w j left'.
 rewrite answer_ren.
 pose (k:=fun i=>g(f i)).
 pose proof(j _ right)as last;rewrite site_ren in last.
 pose proof(and_left _ _ _ left')as body;pose proof(and_left _ _ _ (and_right _ _ _ left'))as arg.
 assert (commutes:derives J(fact(rn k P)(Succ(rn k U))Substitute[Zero;w;a;rn g r])).
 { apply(rows J k h v (rn g l) a w (rn g r) (Supply.join _ _ _ _ _ m j)).
   - unfold site,act,k in body|-*;cbn [rename_term] in body;rewrite !rename_term_comp in body;exact body.
   - unfold site,act,k in arg|-*;rewrite !rename_term_comp in arg;exact arg.
   - unfold site,act,k in last|-*;rewrite !rename_term_comp in last;exact last. }
 pose proof(j _ base)as tables';rewrite tables_ren in tables'.
 pose proof(j _ (m _ dst))as raw;rewrite !model_rename in raw.
 pose proof(j _ (m _ six))as target;rewrite !TypingViews.model_ren in target.
 pose proof(j _ (m _ priced))as price;cbn [rename_formula] in price;unfold BetaSites.room in price;
 rewrite !ArithmeticTermTowerBounds.iterate_rename in price.
 apply (BetaRealization.store J (act g (act f e)) (rn g(rn f U))(rn g(rn f P))(rn g(rn f V))(rn g(rn f H))
     (rn g(rn f n))(rn g(rn f b))(rn g(rn f u))(rn g t)h v a w (rn g r) tables' raw target
     (j _ (m _ inc)) price left').
 unfold k in commutes;rewrite !rename_term_comp;exact commutes.
Qed.
Print Assumptions realize.
