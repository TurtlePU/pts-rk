From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From RankSep Require Import Rules.
From HierarchyTest Require Graphs.
From RankPrefix Require Bank Policy.
Import FirstOrder FunctionalSyntax.

Definition membership : Policy.pattern.
Proof.
 refine {|Policy.syntax:=Bank.bit_at;Policy.meaning:=@Graphs.bit|};[|reflexivity].
 intros k i b ni nb;unfold Bank.bit_at,bin;cbn [free UniformTarget.Cut.in_term];
 rewrite (proj2(Nat.eqb_neq k i)ni),(proj2(Nat.eqb_neq k b)nb);reflexivity.
Defined.
Definition touching {n} (i b:term n):=existential(conjunction
 (Graphs.bit(variable fzero)(trename fsucc i))(Graphs.bit(variable fzero)(trename fsucc b))).
Definition overlap : Policy.pattern.
Proof.
 refine {|Policy.syntax:=Bank.common;Policy.meaning:=@touching|}.
 - intros k i b ni nb;unfold Bank.common,Bank.bit_at,bin;cbn [free UniformTarget.Cut.in_term].
   rewrite(proj2(Nat.eqb_neq k i)ni),(proj2(Nat.eqb_neq k b)nb).
   destruct(k=?S(Nat.max i b));reflexivity.
 - intros C n e i b;unfold Bank.common,Bank.bit_at,bin,touching;cbn [read evaluate tm];
   unfold up,set;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq i (S(Nat.max i b))) ltac:(lia)),(proj2(Nat.eqb_neq b (S(Nat.max i b))) ltac:(lia));reflexivity.
Defined.
