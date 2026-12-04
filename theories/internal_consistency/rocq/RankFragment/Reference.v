(** On the empty search menu the arithmetic predicate for a filter is fixed
    before installing the family. Membership-bounded tests agree with it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From RankCut Require Names Arithmetic.
From HierarchyTest Require Graphs.
From RankExt Require Gate Law.
From RankSep Require Domain Candidate.
From RankMeet Require Rows.
From RankPrefix Require Bank Bounded.
From RankFragment Require Import Reading.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition holds {n} G menu (p:name n):=derives G(Bank.name menu(fst p)(snd p)).
Definition valid {n} G menu (v:nat->name n):=forall i,holds G menu(v i).
Lemma weaken {n} G menu(v:nat->name n) F:valid G menu v->valid(F::G)menu v.
Proof. intros h i;apply under,h. Qed.
Lemma baseline {n} G menu (a h:term n)(nm:derives G(Bank.name menu a h)):
 derives G(Bank.name [] a h).
Proof. apply conjunction_intro;[exact(lhs nm)|]. eapply existential_elim;[exact(rhs nm)|].
 rewrite Bank.range_ren;match goal with |-derives (?M::?J)_=>pose(v:=here_rule J M)end.
 apply(Bank.put _ [] zv);[|exact(rhs v)].
 exact(conjunction_intro _ _ _ _ (lhs(lhs v))(conjunction_intro _ _ _ _ (equality_refl _ _ _) (rhs(rhs(lhs v))))).
Qed.
Lemma rank {n} G menu (a h:term n)(nm:derives G(Bank.name menu a h)):derives G(Arithmetic.name a h).
Proof. exact(Domain.original _ true _ _ (Bank.original _ _ _ _ nm)). Qed.
Lemma member_bit {n} G menu (x a:name n)(nx:holds G menu x)(na:holds G menu a):
 derives G(Graphs.member(fst x)(snd x)(fst a)(snd a))->derives G(Graphs.bit(fst x)(fst a)).
Proof. apply Candidate.bit_from_old;[exact(lhs nx)|exact(lhs na)]. Qed.
Lemma bit_member {n} G menu (x a:name n)(nx:holds G menu x)(na:holds G menu a):
 derives G(Graphs.bit(fst x)(fst a))->derives G(Graphs.member(fst x)(snd x)(fst a)(snd a)).
Proof. apply Rows.from_bit;[exact(Bank.original _ _ _ _ nx)|exact(Bank.original _ _ _ _ na)]. Qed.
Lemma term_valid {n} G menu (v:nat->name n)t (ok:valid G menu v):
 holds G menu(term_at v(Bounded.term_of t)).
Proof. induction t;[apply ok|]. unfold holds in *;cbn [Bounded.term_of term_at fst snd].
 apply conjunction_intro;[apply (Law.full _ (fst(term_at v(Bounded.term_of t))));exact(lhs IHt)|exact(rhs IHt)].
Qed.
Lemma term_shift {n} (v:nat->name n)t:
 term_at(Reading.extend v)(Bounded.term_of(Bounded.shift t))=map_pair Tuple.twice(term_at v(Bounded.term_of t)).
Proof. induction t;cbn;[reflexivity|now rewrite IHt]. Qed.
Lemma lift_name {n} G menu (p:name n)(h:holds G menu p):
 holds(map(frename fsucc)(map(frename fsucc)G))menu(map_pair Tuple.twice p).
Proof. apply Bounded.raised_name,Bounded.raised_name,h. Qed.
Theorem transfer t:forall {n} G src dst(v:nat->name n),valid G src v->valid G dst v->
 derives G(at_name src v(Bounded.formula_of t))->derives G(at_name dst v(Bounded.formula_of t)).
Proof.
 induction t as[a b|a b|p hp q hq|p hp|a p ih];intros n G src dst v old new d;try exact d.
 - apply implication_intro;apply(hq _ _ src dst v (weaken _ _ _ _ old)(weaken _ _ _ _ new)).
   eapply implication_elim;[apply under;exact d|apply(hp _ _ dst src v (weaken _ _ _ _ new)(weaken _ _ _ _ old)),here_rule].
 - apply implication_intro;eapply implication_elim;[apply under;exact d|].
   apply(hp _ _ dst src v (weaken _ _ _ _ new)(weaken _ _ _ _ old)),here_rule.
 - cbn [Bounded.formula_of at_name Theories.mem term_at]in d|-*;rewrite term_shift in d|-*.
   apply universal_intro,universal_intro,implication_intro,implication_intro.
   match goal with |-derives (?E::?N::?J)_=>pose(D:=E::N::J);pose(edge:=here_rule(N::J)E);pose(born:=under _ _ E(here_rule J N))end.
   pose(parent:=lift_name _ _ _ (term_valid _ _ v a old)).
   assert(w:derives D(Bank.name src(variable(fsucc fzero))zv)).
   { apply conjunction_intro;[exact(lhs born)|eapply Bank.inherit;[apply under,under;exact(rhs parent)|exact(lhs(lhs edge))]]. }
   assert(stays:forall menu,valid G menu v->derives D(Bank.name menu(variable(fsucc fzero))zv)->valid D menu(Reading.extend v)).
   { intros menu h head [|i];[exact head|apply under,under,lift_name,h]. }
   apply(ih _ D src dst (Reading.extend v)(stays src old w)(stays dst new born)).
   pose(rule:=Bounded.fresh_body _ _ (Bounded.fresh_body _ _ d)).
   exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ (under _ _ _ (under _ _ _ rule)) w) edge).
Qed.
Print Assumptions transfer.
