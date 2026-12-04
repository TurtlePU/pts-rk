(** A numerical interval is certified by binary leading positions and adjacent
    complete tower levels. Its tests involve numbers, powers and raw bits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTest Require Order.
From UniformTarget Require Cut.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Numerals Readback.
From HierarchyTest Require Language Standard.
From RankWitness Require StandardMember StandardBits.
From Algebraic Require Selection.
From ClosedCut Require Stopped Laws Carrier.
From ClosedGen Require Physical.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift := (trename fsucc).
Local Abbreviation tr2 x := (lift(lift x)).
Local Abbreviation lt' := Order.member.
Local Abbreviation band := Graphs.band.
Definition K {n} (x:term n) := Physical.guard Selection.law x.
Definition shape {n} (x h:term n) := conjunction (band x h) (band h h).
(** The previous complete level is a numerical floor among tower endpoints. *)
Definition floor {n} (r h:term n) :=
 conjunction (lt' r h)
 (universal(implication (lt' v0(lift h))
    (implication(band v0 v0)(less_equal v0(lift r))))).
(** Graphs.power_table uses registers zero and one for the exponent and value. *)
Definition power {n} (j p:term n) := fm (set (fun _=>j) 1 p) Graphs.power_table.
Definition scale {n} (a j:term n) :=
 existential(conjunction(power (lift j) v0)(conjunction(less_equal v0(lift a))
   (lt' (lift a)(addition v0 v0)))).
Definition digit {n} (a j:term n) := conjunction(scale a j)(Graphs.bit j a).
Definition coordinate {n} (x h:term n) := conjunction(shape x h)(Graphs.admitted UniformEmpty.Carrier.cut x h).
Definition record_at {n} (c a h j r:term n) :=
 conjunction (less_equal j c) (conjunction(less_equal r c)
  (conjunction (coordinate j r) (conjunction (digit a j)(floor r h)))).
Definition record {n} (c a h:term n) :=
 existential(existential(record_at (tr2 c)(tr2 a)(tr2 h)(lift v0)v0)).
Definition check {n} (c:term n) :=
 universal(implication(less_equal v0(lift c))
  (universal(implication(less_equal v0(tr2 c))
   (implication (shape(lift v0)v0)(implication (neg(equal v0 zero))
      (record (tr2 c)(lift v0)v0)))))).
Definition segment {n} (c:term n) := conjunction (K c)(check c).
Definition fits {n} (c a h:term n) :=
 conjunction(segment c)(conjunction(less_equal a c)(less_equal h c)).
Definition name {n} (a h:term n) :=
 conjunction (coordinate a h) (existential(fits v0(lift a)(lift h))).

Lemma K_sub {n m} (f:Fin n->term m) t : fsubst f(K t)=K(tsubst f t).
Proof. apply ModelChoice.Virtual.test_sub. Qed.
Lemma lt_sub {n m} (f:Fin n->term m) x y :
 fsubst f(lt' x y)=lt' (tsubst f x)(tsubst f y).
Proof. reflexivity. Qed.
Lemma power_sub {n m} (f:Fin n->term m) j p :
 fsubst f(power j p)=power(tsubst f j)(tsubst f p).
Proof. apply Uniform.Language.fm_sub;intro i;unfold set;destruct(i=?1);reflexivity. Qed.
Create HintDb cut_sub.
#[local] Hint Rewrite @K_sub @lt_sub @power_sub @Language.band_sub @Language.bit_sub
 @Language.admit_sub @Uniform.Language.lift_tm : cut_sub.
Ltac natural := cbn [fsubst tsubst fin_match lift_sub Language.carrier_sub];
 repeat progress (autorewrite with cut_sub;cbn [tsubst fin_match lift_sub Language.carrier_sub]);reflexivity.
Lemma shape_sub {n m} (f:Fin n->term m) x h :
 fsubst f(shape x h)=shape (tsubst f x) (tsubst f h).
Proof. unfold shape;natural. Qed.
#[local] Hint Rewrite @shape_sub : cut_sub.
Lemma floor_sub {n m} (f:Fin n->term m) r h :
 fsubst f(floor r h)=floor (tsubst f r) (tsubst f h).
Proof. unfold floor;natural. Qed.
#[local] Hint Rewrite @floor_sub : cut_sub.
Lemma scale_sub {n m} (f:Fin n->term m) a j :
 fsubst f(scale a j)=scale (tsubst f a) (tsubst f j).
Proof. unfold scale;natural. Qed.
#[local] Hint Rewrite @scale_sub : cut_sub.
Lemma digit_sub {n m} (f:Fin n->term m) a j :
 fsubst f(digit a j)=digit (tsubst f a) (tsubst f j).
Proof. unfold digit;natural. Qed.
#[local] Hint Rewrite @digit_sub : cut_sub.
Lemma coordinate_sub {n m} (f:Fin n->term m) x h :
 fsubst f(coordinate x h)=coordinate (tsubst f x) (tsubst f h).
Proof. unfold coordinate;natural. Qed.
#[local] Hint Rewrite @coordinate_sub : cut_sub.
Lemma record_at_sub {n m} (f:Fin n->term m) c a h j r :
 fsubst f(record_at c a h j r)=record_at (tsubst f c) (tsubst f a) (tsubst f h) (tsubst f j) (tsubst f r).
Proof. unfold record_at;natural. Qed.
#[local] Hint Rewrite @record_at_sub : cut_sub.
Lemma record_sub {n m} (f:Fin n->term m) c a h :
 fsubst f(record c a h)=record (tsubst f c) (tsubst f a) (tsubst f h).
Proof. unfold record;natural. Qed.
#[local] Hint Rewrite @record_sub : cut_sub.
Lemma check_sub {n m} (f:Fin n->term m) c :
 fsubst f(check c)=check (tsubst f c).
Proof. unfold check;natural. Qed.
#[local] Hint Rewrite @check_sub : cut_sub.
Lemma segment_sub {n m} (f:Fin n->term m) c :
 fsubst f(segment c)=segment (tsubst f c).
Proof. unfold segment;natural. Qed.
#[local] Hint Rewrite @segment_sub : cut_sub.
Lemma fits_sub {n m} (f:Fin n->term m) c a h :
 fsubst f(fits c a h)=fits (tsubst f c) (tsubst f a) (tsubst f h).
Proof. unfold fits;natural. Qed.
#[local] Hint Rewrite @fits_sub : cut_sub.
Lemma name_sub {n m} (f:Fin n->term m) a h :
 fsubst f(name a h)=name (tsubst f a) (tsubst f h).
Proof. unfold name;natural. Qed.
#[local] Hint Rewrite @name_sub : cut_sub.
