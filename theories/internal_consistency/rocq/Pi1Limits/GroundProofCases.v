(** The length of an R4 case split can be nonstandard in the intended
    arithmetic use. Here the primitive proof-relevant source tree has one
    fixed ceiling on its intermediate formula ranks for every length. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := GroundDegreeCases.level.
Lemma neg_level {n} (p:formula n) : level (neg p) = S (level p).
Proof. change(Nat.max (S(level p)) 1 = S(level p));lia. Qed.
Lemma flat {n} (xs:list(formula n)) k (pos:1<=k)
 (members:forall p,In p xs -> level p+2<=k) : level (flat_disjunction xs)<=k.
Proof. induction xs as [|p xs ih];[exact pos|].
 change (Nat.max (S(level(neg p))) (level(flat_disjunction xs))<=k).
 rewrite neg_level. apply Nat.max_lub;[specialize(members p (or_introl eq_refl));lia|].
 apply ih;intros q h;apply members;now right. Qed.

(* Branches are indexed by positions, to select certificates in Type without
   eliminating an inhabited list-membership proposition into data. *)
Lemma fold_map {X n} G (B:formula n) (F:X->formula n) k (room:level B+2<=k) : forall xs,
 (forall i,In i xs->level(F i)+2<=k) -> ticket k (neg B::G) (flat_disjunction(map F xs)) ->
 (forall i,In i xs->ticket k (F i::G) B) -> ticket k (neg B::G) falsity.
Proof.
 induction xs as [|i xs ih];intros paid head branches;[exact head|].
 apply ih;[intros j member;apply paid;now right| |intros j member;apply branches;now right].
 change(ticket k (neg B::G)(implication (neg(F i))(flat_disjunction(map F xs)))) in head.
 apply(mp _ _ k head). apply imp_intro.
 - change (level(neg(F i))<=k). rewrite neg_level. specialize(paid i (or_introl eq_refl));lia.
 - apply(mp B falsity k).
   + apply assume;[now right;left|change (level(neg B)<=k);rewrite neg_level;lia].
   + eapply move;[apply branches;now left|]. intros D [<-|member];[now left|now right;right].
Defined.
Lemma cases {X n} G (B:formula n) (F:X->formula n) k xs (room:level B+2<=k)
 (paid:forall i,In i xs->level(F i)+2<=k) (options:ticket k G (flat_disjunction(map F xs)))
 (branches:forall i,In i xs->ticket k (F i::G) B) : ticket k G B.
Proof. apply dne,imp_intro;[change (level(neg(neg B))<=k); rewrite !neg_level;lia|].
 apply(fold_map G B F k room xs paid);[eapply move;[exact options|intros;now right]|exact branches]. Defined.

Lemma r4 {n} (G:list(formula n)) bound (t:term n) k (room:13<=k) :
 ticket k G (implication (less_equal t (numeral bound))
    (flat_disjunction (map (fun i=>equal t (numeral i)) (seq 0 (S bound))))).
Proof.
 pose (raw := @GroundEmitRules.ax_bound n bound).
 assert (fee: level (@universal n (implication (less_equal (variable fzero) (numeral bound))
     (flat_disjunction (map (fun i=>equal (variable fzero) (numeral i)) (seq 0 (S bound))))))<=k).
 { change(Nat.max 4 (Nat.max 13 (Nat.max 7 (level (flat_disjunction
     (map (fun i=>equal (variable (@fzero n)) (numeral i)) (seq 0 (S bound)))))))<=k).
   rewrite GroundDegreeCases.bounded_choices_level. exact room. }
 pose proof (inst _ t k (scheme _ k raw fee : ticket k G _)) as use.
 change (ticket k G (implication (less_equal t (tsubst (fin_match t variable) (numeral bound)))
    (fsubst (fin_match t variable) (choices (variable fzero) (seq 0 (S bound)))))) in use.
 rewrite subst_numeral,subst_choices in use. exact use.
Defined.
Theorem below {n} G (B:formula n) (t:term n) bound k (room:13<=k) (answer:level B+2<=k)
 (inside:ticket k G (less_equal t (numeral bound)))
 (branches:forall i,i<=bound->ticket k (equal t(numeral i)::G) B) : ticket k G B.
Proof.
 apply(cases G B (fun i=>equal t(numeral i)) k (seq 0 (S bound)) answer).
 - intros;change(8<=k);lia.
 - apply(mp _ _ k (r4 G bound t k room) inside).
 - intros i member;apply branches;apply in_seq in member;lia.
Defined.
Print Assumptions r4.
Print Assumptions below.
