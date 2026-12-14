From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph PRAMFiniteVerifier PRAMPortBook.
Set Universe Polymorphism.
Lemma orientation {S:Set} pol ar (T:S->S->option(graph@{Set Set Set Set} S nat)) K:rules_well_formed pol ar T K->
 forall x y g,T x y=Some g->T y x=None.
Proof.
 intros OK x y g R;destruct(OK x y g R)as [P[N _]];destruct(T y x)as [h|]eqn:F;[|reflexivity];
 destruct(OK y x h F)as [C _];congruence.
Qed.
Theorem unique a m c x y g h:PRAMFiniteVerifier.table a m c x y=Some g->
 (PRAMFiniteVerifier.table a m c x y=Some h \/ PRAMFiniteVerifier.table a m c y x=Some h)->g=h.
Proof.
 intros G [E|E];[congruence|pose proof(orientation _ _ _ _ (PRAMFiniteVerifier.signature a m c) x y g G);congruence].
Qed.
