(** The actual Kuratowski finiteness formula and its definable elimination
    rule in answer-relative H. A membership case is split only under J. *)
From Hw Require Import Theories Syntax HSetoidSemantics HOrdinalGraphs HSetoidFiniteSets.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardCompare RelativeCardPairs RelativeCardTables.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation empty := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation inc := (RelativeCardSets.included B M).
Local Abbreviation def := (RelativeCardSets.definable B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation tm := (hs_term_denote M).
Definition join x u y := forall z, R z y <-> J (R z x \/ E z u).
Definition finite a := forall c,
 (forall e,empty e -> R e c) ->
 (forall x u y,R x c -> R u a -> join x u y -> R y c) -> R a c.

Lemma adjoin_read v x u y : reads v (hcs_adjoin_formula x u y) <-> join (tm v x)(tm v u)(tm v y).
Proof.
 unfold hcs_adjoin_formula,h_instance. rewrite RelativeHLogic.substitution.
 unfold hcs_adjoin_template,join. split;intros all z;specialize(all z).
 - apply RelativeCardPairs.iff_read in all. rewrite RelativeHLogic.alternative in all. exact all.
 - apply RelativeCardPairs.iff_read. rewrite RelativeHLogic.alternative. exact all.
Qed.
Lemma finite_read v : reads v hcs_finite_template <-> finite (v 0).
Proof.
 split;intros all c base step.
 - apply (all c);[exact base|].
   intros x u y xc ua joined. apply(step x u y xc ua).
   exact(proj1(adjoin_read _ _ _ _)joined).
 - apply (all c);[exact base|].
   intros x u y xc ua joined. apply(step x u y xc ua).
   apply adjoin_read;exact joined.
Qed.
Lemma finite_at v t : reads v (hcs_finite_formula t) <-> finite(tm v t).
Proof. unfold hcs_finite_formula,h_instance;rewrite RelativeHLogic.substitution,finite_read;reflexivity. Qed.
Lemma join_included x u y a (xa:inc x a)(ua:R u a)(j:join x u y) : inc y a.
Proof.
 intros z zy deny. apply (proj1(j z)zy). intros [zx|zu];[exact(xa z zx deny)|].
 exact(proj2(RelativeCardOrdinals.transfer B M hm z u a zu)ua deny).
Qed.
Lemma empty_finite e (h:empty e) : finite e.
Proof. intros c base _;exact(base e h). Qed.
Lemma join_finite x u y (fx:finite x)(j:join x u y) : finite y.
Proof.
 intros c base step. apply (step x u y);[|apply j,RelativeR.unit;right;apply refl|exact j].
 apply (fx c base). intros d z t dc zx. apply(step d z t dc).
 apply j,RelativeR.unit;now left.
Qed.
Lemma join_unique x u y z (a:join x u y)(b:join x u z):E y z.
Proof. apply RelativeCardSets.extensional;[exact hm|intro t;rewrite (a t),(b t);reflexivity]. Qed.
Lemma join_exists x u (cx:core x)(cu:core u):J(exists y,core y /\ join x u y).
Proof.
 intro no. apply(RelativeCardCompare.common B M hm x u cx cu);intros[d [cd [trans [xd ud]]]].
 assert(predicate:def(fun z=>J(R z x \/ E z u))).
 { exists(Or(mem(Var 0)(Var 1))(Eq(Var 0)(Var 2))),(fun i=>match i with 0=>x|_=>u end).
   split;[reflexivity|intro z;apply RelativeHLogic.alternative]. }
 apply(RelativeCardCore.comprehension B M hm d _ cd predicate);intros[y [cy spec]].
 apply no;exists y;split;[exact cy|]. intro z;rewrite spec;split;[tauto|].
 intro hit;split;[|exact hit]. intro deny;apply hit;intros[zx|zu].
 - exact(trans x xd z zx deny).
 - exact(proj2(RelativeCardOrdinals.transfer B M hm z u d zu)ud deny).
Qed.

Theorem eliminate a (ca:core a)(fa:finite a) P (predicate:def P)
 (base:forall e,empty e -> P e)
 (step:forall x u y,inc x a -> R u a -> join x u y -> P x -> P y):P a.
Proof.
 apply(RelativeCardSets.definable_stable B M P predicate a);intro deny.
 apply(RelativeCardCore.powerset B M hm a ca);intros[p [cp power]].
 apply(RelativeCardSets.separation B M hm p P predicate);intros[c sel].
 apply deny. assert(hit:R a c);[apply fa|exact(proj2(proj1(sel a)hit))].
 - intros e he. apply sel;split;[apply power;intros z ze no;exact(he z ze)|exact(base e he)].
 - intros x u y xc ua joined. destruct(proj1(sel x)xc)as[xp px].
   pose proof(proj1(power x)xp)as xa. apply sel;split.
   + apply power;exact(join_included x u y a xa ua joined).
   + exact(step x u y xa ua joined px).
Qed.
End Objects.
Print Assumptions finite_read.
Print Assumptions eliminate.
