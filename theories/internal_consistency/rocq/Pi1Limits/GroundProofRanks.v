(** Maximum formation rank of the actual intermediate source judgments of a
    proof-relevant R deduction. The grade is that of its original PTS type.
    Numerical term substitutions and rule-free changes of context cost none. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundEmitRules.
From Pi1Limits Require GroundDegreeCases.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := (@GroundDegreeCases.level).

Fixpoint peak {n G A} (p:@GroundEmitRules.derives n G A) : nat :=
  Nat.max (level n A) (match p with
  | GroundEmitRules.implication_intro _ _ _ _ t | GroundEmitRules.conjunction_left _ _ _ _ t
  | GroundEmitRules.conjunction_right _ _ _ _ t | GroundEmitRules.disjunction_left _ _ _ _ t
  | GroundEmitRules.disjunction_right _ _ _ _ t | GroundEmitRules.universal_intro _ _ _ t
  | GroundEmitRules.universal_elim _ _ _ _ t | GroundEmitRules.existential_intro _ _ _ _ t
  | GroundEmitRules.classical _ _ _ t => peak t
  | GroundEmitRules.implication_elim _ _ _ _ t u | GroundEmitRules.conjunction_intro _ _ _ _ t u
  | GroundEmitRules.equality_replace _ _ _ _ _ t u | GroundEmitRules.existential_elim _ _ _ _ t u =>
      Nat.max (peak t) (peak u)
  | GroundEmitRules.disjunction_elim _ _ _ _ _ t u v => Nat.max (peak t) (Nat.max (peak u) (peak v))
  | _ => 0 end).

Lemma conclusion {n G A} (p:@GroundEmitRules.derives n G A) : level n A <= peak p.
Proof. destruct p;apply Nat.le_max_l. Qed.
Lemma weak {n G A} (p:@GroundEmitRules.derives n G A) : forall J move,
  peak (GroundEmitRules.weakening G A p J move) = peak p.
Proof. unfold GroundEmitRules.weakening. induction p;intros;cbn [GroundEmitRules.derives_rect GroundEmitRules.derives_rec peak];
  rewrite ?IHp,?IHp1,?IHp2,?IHp3; reflexivity. Qed.
Lemma cast {n G} {A A':formula n} (e:A=A') (p:GroundEmitRules.derives G A) :
  peak (eq_rect A (GroundEmitRules.derives G) p A' e) = peak p.
Proof. destruct e;reflexivity. Qed.
Definition ticket {n} cap G (A:formula n) := {p:GroundEmitRules.derives G A | peak p <= cap}.
Lemma lift {n G A k j} (le:k<=j) (p:@ticket n k G A) : ticket j G A.
Proof. destruct p as [p paid];exists p;lia. Defined.
Lemma move {n G A k} (p:@ticket n k G A) J (h:forall B,In B G->In B J) : ticket k J A.
Proof. destruct p as [p paid];exists (GroundEmitRules.weakening G A p J h);now rewrite weak. Defined.
Lemma assume {n G} (A:formula n) k (member:In A G) (room:level n A<=k) : ticket k G A.
Proof. exists(GroundEmitRules.hypothesis n G A member);cbn [peak];lia. Defined.
Lemma scheme {n G} (A:formula n) k (rule:GroundEmitRules.axiom A) (room:level n A<=k) : ticket k G A.
Proof. exists(GroundEmitRules.theory n G A rule);cbn [peak];lia. Defined.
Lemma imp_intro {n G} (A B:formula n) k (room:level n (implication A B)<=k)
 (p:ticket k (A::G) B) : ticket k G (implication A B).
Proof. destruct p as [p paid];exists(GroundEmitRules.implication_intro n G A B p);cbn [peak];lia. Defined.
Lemma mp {n G} (A B:formula n) k (p:ticket k G (implication A B)) (q:ticket k G A) : ticket k G B.
Proof. destruct p as [p a],q as [q b];pose proof(conclusion p) as h.
 change (Nat.max (S(level n A))(level n B) <= peak p) in h.
 exists(GroundEmitRules.implication_elim n G A B p q);cbn [peak];lia. Defined.
Lemma inst {n G} (A:formula (S n)) (t:term n) k (p:ticket k G (universal A)) : ticket k G (instantiate A t).
Proof. destruct p as [p paid];pose proof(conclusion p) as h.
 change (Nat.max 4 (Nat.max 13 (level (S n) A)) <= peak p) in h.
 exists(GroundEmitRules.universal_elim n G A t p);cbn [peak]. unfold instantiate.
 rewrite GroundDegreeCases.level_substitution;lia. Defined.
Lemma dne {n G} (A:formula n) k (p:ticket k G (neg (neg A))) : ticket k G A.
Proof. destruct p as [p paid];pose proof(conclusion p) as h.
 change (Nat.max (S(Nat.max (S(level n A))1))1 <= peak p) in h.
 exists(GroundEmitRules.classical n G A p);cbn [peak];lia. Defined.
Lemma change_equal {n G} (A:formula(S n)) (s t:term n) k
 (eqv:ticket k G (equal s t)) (p:ticket k G (instantiate A s)) : ticket k G (instantiate A t).
Proof. destruct p as [p paid],eqv as [q qpaid];pose proof(conclusion p) as h.
 exists(GroundEmitRules.equality_replace n G A s t q p);cbn [peak];unfold instantiate in *.
 rewrite !GroundDegreeCases.level_substitution in *;lia. Defined.
Print Assumptions weak.
Print Assumptions inst.
Print Assumptions change_equal.
