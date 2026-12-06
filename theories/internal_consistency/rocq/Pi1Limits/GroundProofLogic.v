(** Both signs of the logical connectives at their actual R formulas. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks GroundProofCases GroundProofOrder GroundProofAtoms.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := GroundDegreeCases.level.
Lemma both {n G} (A B:formula n) k (room:level (conjunction A B)<=k)
 (p:ticket k G A)(q:ticket k G B) : ticket k G (conjunction A B).
Proof. destruct p as [p paid],q as [q qb];exists(GroundEmitRules.conjunction_intro n G A B p q);cbn[peak];lia. Defined.
Lemma left {n G} (A B:formula n) k (room:level A<=k) (p:ticket k G(conjunction A B)) : ticket k G A.
Proof. destruct p as [p paid];exists(GroundEmitRules.conjunction_left n G A B p);cbn[peak];lia. Defined.
Lemma right {n G} (A B:formula n) k (room:level B<=k) (p:ticket k G(conjunction A B)) : ticket k G B.
Proof. destruct p as [p paid];exists(GroundEmitRules.conjunction_right n G A B p);cbn[peak];lia. Defined.
Lemma under {n G} (A B:formula n) k (p:ticket k G A) : ticket k (B::G) A.
Proof. eapply move;[exact p|intros;now right]. Defined.
Lemma opposite {n G} (A:formula n) k (yes:ticket k G A)(no:ticket k G(neg A)) : ticket k G falsity.
Proof. exact(mp A falsity k no yes). Defined.
Lemma has_neg {n G} (A:formula n) k (room:level A+1<=k) (no:ticket k (A::G) falsity) : ticket k G(neg A).
Proof. apply imp_intro;[change(level(neg A)<=k);rewrite neg_level;lia|exact no]. Defined.
Lemma implication_report {n G} (A B:formula n) a b k (bounds:level A+4<=k /\ level B+4<=k)
 (p:ticket k G(signed a A))(q:ticket k G(signed b B)) : ticket k G(signed (implb a b)(implication A B)).
Proof.
 destruct a,b;cbn [signed implb] in *.
 - apply imp_intro; [change(Nat.max (S(level A))(level B)<=k);lia|apply under,q].
 - apply has_neg; [change(Nat.max (S(level A))(level B)+1<=k);lia|].
   apply(opposite B k);[eapply mp;[apply assume;[now left|change(Nat.max (S(level A))(level B)<=k);lia]|apply under,p]|apply under,q].
 - apply imp_intro; [change(Nat.max (S(level A))(level B)<=k);lia|apply under,q].
 - apply imp_intro;[change(Nat.max (S(level A))(level B)<=k);lia|].
   apply absurd;[lia|]. apply(opposite A k);[apply assume;[now left|lia]|apply under,p].
Defined.
Lemma and_report {n G} (A B:formula n) a b k (bounds:level A+4<=k /\ level B+4<=k)
 (p:ticket k G(signed a A))(q:ticket k G(signed b B)) : ticket k G(signed (andb a b)(conjunction A B)).
Proof.
 assert(room:level(conjunction A B)+1<=k)by(change(S(Nat.max(S(level A))(Nat.max(S(level B))1))+1<=k);lia).
 destruct a,b;cbn [signed andb] in *.
 - apply both;[lia|exact p|exact q].
 - apply has_neg;[lia|]. apply(opposite B k);[eapply right;[lia|apply assume;[now left|lia]]|apply under,q].
 - apply has_neg;[lia|]. apply(opposite A k);[eapply left;[lia|apply assume;[now left|lia]]|apply under,p].
 - apply has_neg;[lia|]. apply(opposite A k);[eapply left;[lia|apply assume;[now left|lia]]|apply under,p].
Defined.
Print Assumptions implication_report.
Print Assumptions and_report.
