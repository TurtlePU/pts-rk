(** For a standard outer Ackermann code, its highest set bit suffices
    simultaneously for every smaller admitted rank. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Selector.
From Uniform Require Standard.
From UniformTest Require Order.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Numerals Readback Controls.
From HierarchyTest Require Standard.
From RankWitness Require Cone StandardBits.
Import ListNotations FirstOrder FunctionalSyntax.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Notation "'sh' x" := (trename fsucc x) (at level 10).
Local Abbreviation rank := Readback.rank.
Local Abbreviation tower := FiniteCodes.tower.

Definition witness := Nat.log2.

Lemma rank_monotone x y : x <= y -> rank x <= rank y.
Proof.
  intro xy.
  destruct (Standard.hull_total x) as [i [[lo hi] rx]].
  destruct (Standard.hull_total y) as [j [[bot top] ry]].
  change (S (rank x) = tower (S i)) in rx.
  change (S (rank y) = tower (S j)) in ry.
  destruct (Nat.le_gt_cases i j) as [ij|ji].
  - pose proof (FiniteCodes.tower_mono (S i) (S j) ltac:(lia)). lia.
  - pose proof (FiniteCodes.tower_mono (S j) i ltac:(lia)). lia.
Qed.

Lemma native a b (below : rank b < rank a) :
  FiniteCodes.member (witness a) a /\ rank b <= rank (witness a).
Proof.
  assert (in_top : FiniteCodes.member (rank b) (rank a)).
  { apply Readback.tier_member. rewrite !Readback.rank_fixed. auto. }
  set (k := S (S a)).
  assert (fit : a < tower k) by (pose proof (Arithmetic.height_le k); unfold k in *; lia).
  rewrite (Readback.rank_at k a fit) in in_top.
  apply (FiniteCodes.hull_law k a (rank b) fit) in in_top as [i [mem sub]].
  pose proof (FiniteCodes.member_smaller _ _ mem) as small.
  split.
  - apply Nat.bit_log2. lia.
  - eapply Nat.le_trans; [apply FiniteCodes.subset_le in sub; exact sub|].
    rewrite <-Readback.rank_at by lia.
    apply rank_monotone. unfold witness.
    destruct (Nat.le_gt_cases i (Nat.log2 a)); [assumption|].
    unfold FiniteCodes.member in mem. rewrite Nat.bits_above_log2 in mem by lia. discriminate.
Qed.

(** R4 reduces a strict predecessor of a numeral to one of the
    genuinely smaller numeral cases, in the original deduction system. *)
Lemma predecessors {n} G (x : term n) k Z
    (inside : derives G (Order.member x (num k)))
    (cases : forall i, i < k -> derives (equal x (num i)::G) Z) :
  derives G Z.
Proof.
  eapply bound_cases; [exact (conjunction_left _ _ _ _ inside)|intros i fit].
  destruct (Nat.eq_dec i k) as [->|different]; [|apply cases; lia].
  apply source_ex_falso. eapply implication_elim; [apply under; exact (conjunction_right _ _ _ _ inside)|apply here_rule].
Qed.

Lemma cone_ground {n} G i j (ij : i<=j) :
  @derives n G (Cone.includes (num i) (num j)).
Proof.
  apply universal_intro, implication_intro. rewrite !rename_numeral.
  apply (predecessors _ (variable fzero) i); [apply here_rule|].
  intros t ti. apply (Order.named_member _ _ t j); [apply here_rule|lia].
Qed.

Theorem ground {n} G a b (below : rank b < rank a) :
  @derives n G (conjunction
    (Graphs.member (num(witness a)) (num(rank(witness a))) (num a) (num(rank a)))
    (Cone.includes (num(rank b)) (num(rank(witness a))))).
Proof.
  destruct (native a b below) as [bit dominates].
  apply conjunction_intro; [|apply cone_ground,dominates].
  apply conjunction_intro.
  - apply (Order.named_member _ _ (rank(witness a))); [apply equality_refl|].
    exact (proj1 (proj1 (Readback.tier_member _ _) bit)).
  - apply disjunction_right,StandardBits.bit_ground,bit.
Qed.

Local Lemma diagonal_name {n} G (c : Carrier.carrier n) (h t : term n)
    (name : derives G (equal h t)) (ad : derives G (Graphs.admitted c h h)) :
  derives G (Graphs.admitted c t t).
Proof.
  set (f := Graphs.admitted (Carrier.lift c) (variable fzero) (variable fzero)).
  assert (sub : forall u, instantiate f u = Graphs.admitted c u u).
  { intro u. unfold instantiate,f. rewrite Language.admit_sub.
    destruct c; cbn [Language.carrier_sub Carrier.lift tsubst fin_match];
      [rewrite instance_shift_term|]; reflexivity. }
  rewrite <-sub. eapply equality_replace; [exact name|rewrite sub; exact ad].
Qed.

(** The name is selected inside an R4 case split. The caller never
    supplies a numeral for the independently admitted inner rank. *)
Theorem rank_cases {n} G c (b h : term n) k Z
    (names : forall i, derives G (Carrier.domain c (num i)))
    (ad : derives G (Graphs.admitted c b h))
    (inside : derives G (Order.member h (num k)))
    (use : forall i, i < k -> rank i = i -> derives (equal h (num i)::G) Z) :
  derives G Z.
Proof.
  eapply predecessors; [exact inside|intros i fit].
  destruct (Nat.eq_dec (rank i) i) as [fixed|apart]; [exact (use i fit fixed)|].
  pose proof (diagonal_name _ c h (num i) (here_rule G _)
    (under _ _ _ (Graphs.full_admitted G c b h ad))) as named.
  pose proof (Numerals.exact _ c i (num i) (under _ _ _ (names i))
    (under _ _ _ (names (rank i))) named) as eqn.
  apply source_ex_falso. eapply implication_elim; [|exact eqn]. apply theory, ax_neq; lia.
Qed.

Local Lemma cone_at_name {n} G (h : term n) i j
    (name : derives G (equal h (num i))) (incl : derives G (Cone.includes (num i) (num j))) :
  derives G (Cone.includes h (num j)).
Proof.
  set (f := Cone.includes (@variable (S n) fzero) (num j)).
  assert (sub : forall t, instantiate f t = Cone.includes t (num j)).
  { intro t. unfold instantiate,f,Cone.includes,Order.member,neg.
    cbn [fsubst tsubst fin_match lift_sub]. now rewrite !Language.L.lift_tm,subst_numeral. }
  rewrite <-sub. eapply equality_replace; [apply eq_sym_rule; exact name|rewrite sub; exact incl].
Qed.

Definition packet {n} (c : Carrier.carrier n) a (h : term n) :=
  let z := num (witness a) in let rz := num (rank (witness a)) in
  conjunction (Graphs.admitted c z rz)
    (conjunction (Graphs.member z rz (num a) (num(rank a))) (Cone.includes h rz)).

Theorem realize {n} G c a (b h : term n)
    (names : forall i, derives G (Carrier.domain c (num i)))
    (ad : derives G (Graphs.admitted c b h))
    (inside : derives G (Order.member h (num(rank a)))) :
  derives G (packet c a h).
Proof.
  apply (rank_cases G c b h (rank a)); try assumption.
  intros i fit fixed.
  assert (less : rank i < rank a) by lia.
  pose proof (@ground n (equal h (num i)::G) a i less) as result.
  apply conjunction_intro.
  - apply Numerals.admitted; apply under,names.
  - apply conjunction_intro; [exact (conjunction_left _ _ _ _ result)|].
    eapply cone_at_name; [apply here_rule|].
    pose proof (conjunction_right _ _ _ _ result) as cone. now rewrite fixed in cone.
Qed.

Theorem stopped {n} G (g cap : term n) a (b h : term n)
    (boundary : derives G (Selector.boundary g)) (level : derives G (Selector.level g cap))
    (ad : derives G (Graphs.admitted (Carrier.segment cap) b h))
    (inside : derives G (Order.member h (num(rank a)))) :
  derives G (packet (Carrier.segment cap) a h).
Proof. eapply realize; [intro; eapply Controls.finite_domain; eassumption|exact ad|exact inside]. Qed.

Theorem continuing {n} G a (b h : term n)
    (ad : derives G (Graphs.admitted Carrier.cut b h))
    (inside : derives G (Order.member h (num(rank a)))) :
  derives G (packet Carrier.cut a h).
Proof. eapply realize; [apply Uniform.Standard.all_standard|exact ad|exact inside]. Qed.

Print Assumptions native.
Print Assumptions ground.
Print Assumptions rank_cases.
Print Assumptions stopped.
Print Assumptions continuing.
