(** Congruence of every original term under equinumerosity of the inputs.
    Each valuation can use its own two distinct tags. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit RelativeCardProduct RelativeCardPower RelativeCardOrder RelativeCardImage RelativeCardBase RelativeCardAtoms.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).

Lemma sum_across l r l' r' a b c a' b' p (cl:core l)(cr:core r)(cl':core l')(cr':core r')
 (ca:core a)(cb:core b)(cc:core c)(ca':core a')(cb':core b')(cp:core p)(apart:E l r->B)(apart':E l' r'->B)
 (one:RelativeCardSum.sum B M l r a b c)(two:RelativeCardSum.sum B M l' r' a' b' p)(aa:eqc a a')(bb:eqc b b'):eqc c p.
Proof.
 apply RelativeHLogic.stable;intro no;apply(RelativeCardSum.copy_exists B M hm l a cl ca);intros [i [ci left]].
 apply(RelativeCardSum.copy_exists B M hm r b cr cb);intros [j [cj right]].
 destruct(RelativeCardSum.split_sum B M hm l r a b c i j one left right apart)as [u sep].
 apply no,(RelativeCardSum.union_sum B M hm l' r' i j c a' b' p cl' cr' ca' cb' cc cp apart' u sep two);try assumption.
 - exact(RelativeCardCompose.compose B M hm i a a' ci ca' (RelativeCardCompose.copy B M hm l a i cl ca ci left)aa).
 - exact(RelativeCardCompose.compose B M hm j b b' cj cb' (RelativeCardCompose.copy B M hm r b j cr cb cj right)bb).
Qed.
Variable l r l' r':term.
Variable w w':hs_valuation M.
Variable cl:core(tm w l). Variable cr:core(tm w r).
Variable cl':core(tm w' l'). Variable cr':core(tm w' r').
Variable apart:E(tm w l)(tm w r)->B. Variable apart':E(tm w' l')(tm w' r')->B.
Variable env:forall i,core(w i). Variable env':forall i,core(w' i).
Variable env_eq:forall i,eqc(w i)(w' i).
Local Abbreviation val := (fun t x=>RelativeCardTerms.value B M l r t w x).
Local Abbreviation val' := (fun t x=>RelativeCardTerms.value B M l' r' t w' x).
Local Abbreviation paid := (fun t x=>RelativeCardValues.in_core B M hm l r t w x cl cr env).
Local Abbreviation paid' := (fun t x=>RelativeCardValues.in_core B M hm l' r' t w' x cl' cr' env').
Theorem term_congruence t:forall x y,val t x->val' t y->eqc x y.
Proof.
 induction t as [i|c|f a ih|f a ih b jh];intros x y vx vy.
 - exact(RelativeCardAtoms.eq_move B M hm (w i)(w' i)x y vx vy (env_eq i)).
 - apply(RelativeCardZero.empty_equiv B M x y vy),vx.
 - pose proof(paid _ _ vx)as cx;pose proof(paid' _ _ vy)as cy.
   apply RelativeCardTerms.unary_value in vx,vy. apply RelativeHLogic.stable;intro no;apply vx;intros [i [ai fx]];apply vy;intros [j [aj fy]].
   pose proof(paid a i ai)as ci;pose proof(paid' a j aj)as cj. apply no.
   destruct f.
   + exact(RelativeCardExtend.add_point B M hm i j i j x y ci cj cx cy (RelativeCardPoint.apart B M hm i)
     (RelativeCardPoint.apart B M hm j)(RelativeCardPoint.literal B M i x fx)(RelativeCardPoint.literal B M j y fy)(ih i j ai aj)).
   + exact(RelativeCardImage.powers B M hm i j x y ci cj cx cy fx fy (ih i j ai aj)).
 - pose proof(paid _ _ vx)as cx;pose proof(paid' _ _ vy)as cy. apply RelativeCardTerms.binary_value in vx,vy.
   apply RelativeHLogic.stable;intro no;apply vx;intros [i [j [ai [bj fx]]]];apply vy;intros [s [t [as' [bt fy]]]].
   pose proof(paid a i ai)as ci;pose proof(paid b j bj)as cj;pose proof(paid' a s as')as cs;pose proof(paid' b t bt)as ct.
   apply no;destruct f.
   + exact(sum_across _ _ _ _ i j x s t y cl cr cl' cr' ci cj cx cs ct cy apart apart' fx fy (ih i s ai as')(jh j t bj bt)).
   + exact(RelativeCardProduct.congruent B M hm i j s t x y ci cj cs ct cx cy fx fy (ih i s ai as')(jh j t bj bt)).
Qed.
End Objects.
Print Assumptions term_congruence.
