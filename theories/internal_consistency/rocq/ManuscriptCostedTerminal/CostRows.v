(** Compose closed recipes for mass and cost rows. The reserve includes
    every local, the written head query and each child query's own reserve. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTerminal Require ObserverRows.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Record recipe (q:query):= certify {
 reserve:term;
 realize:forall G V H,derives G(model V H)->derives G(Le reserve V)->derives G(ask H V q)
}.
Arguments certify {_} _ _.
Arguments reserve {_} _.
Arguments realize {_} _ {_ _ _} _ _.
Fixpoint recipes (qs:list query):Type:=match qs with []=>unit|q::rest=>(recipe q*recipes rest)%type end.
Fixpoint storage qs:recipes qs->term:=match qs return recipes qs->term with
 |[]=>fun _=>Zero |q::rest=>fun r=>Add(reserve(fst r))(storage rest(snd r)) end.
Lemma children_ready G V H qs (M:derives G(model V H)):forall r:recipes qs,derives G(Le(storage qs r)V)->facts G V H qs.
Proof.
 induction qs as [|q qs IH];intros r L;[exact tt|]. split.
 - apply (realize(fst r) M);eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L].
 - apply (IH(snd r));eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact L].
Defined.
Definition slot_values (xs:list term) i:=nth i xs Zero.
Definition build r xs (children0:recipes(children r(slot_values xs))):recipe(output r(slot_values xs)).
Proof.
 pose (q:=output r(slot_values xs)). pose (xs0:=ObserverRows.sum xs).
 refine(certify (Add(request q)(Add xs0(storage _ children0))) _).
 intros G V H M L. pose (rest:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G _ _) L).
 eapply install;[exact M| |apply(children_ready _ _ _ _ M children0);eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact rest]|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]].
 intro j;eapply transitive;[apply ObserverRows.at_sum|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact rest]].
Defined.
Local Abbreviation z:=(atom NZero).
Local Abbreviation nilc:=(atom GEmpty).
Definition ground:recipe(fm true z (Succ Zero)):=build CostProgram.ground [] tt.
Definition nil_domain:recipe(fm false nilc Zero):=build empty [] tt.
Definition arrow xs q x p (X:recipe(fm false xs x))(P:recipe(fm true q p)):recipe(fm true(pair_term xs q)(mass_arrow x p)):=
 build CostProgram.arrow [xs;q;x;p] (X,(P,tt)).
Definition cons_domain q xs p x (Q:recipe(fm true q p))(X:recipe(fm false xs x)):recipe(fm false(pair_term q xs)(Add p x)):=
 build cons [q;xs;p;x](Q,(X,tt)).
Definition sort0:recipe(wt true z(atom CSort)(Succ Zero)(Succ Zero)):=build sort_leaf [] tt.
Definition var0 q p (Q:recipe(fm true q p)):recipe(wt true q(atom CVar)p p):=build var_leaf [q;p](Q,tt).
Definition lam xs q d x p h (X:recipe(fm false xs x))(T:recipe(wt true q d p h)):
 recipe(wt true(pair_term xs q)(unary CAbstraction d)(mass_arrow x p)(Add(mass_arrow x p)h)):=
 build lambda [xs;q;d;x;p;h](X,(T,tt)).
Definition app q xs df ds p x h j (Q:recipe(fm true q p))(F:recipe(wt true(pair_term xs q)df(mass_arrow x p)h))
 (U:recipe(wt false xs ds x j)):recipe(wt true q(pair_term xs(pair_term df ds))p(cost_app p h j)):=
 build application [q;xs;df;ds;p;x;h;j](Q,(F,(U,tt))).
Definition nil_args:recipe(wt false nilc nilc Zero Zero):=build no_args [] tt.
Definition cons_args q xs d ds p x h j (Q:recipe(wt true q d p h))(X:recipe(wt false xs ds x j)):
 recipe(wt false(pair_term q xs)(pair_term d ds)(Add p x)(Add h j)):=
 build more_args [q;xs;d;ds;p;x;h;j](Q,(X,tt)).
