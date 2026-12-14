(** Coextensive names have the same rank, with both names arbitrary. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From UniformReadback Require Boundary.
From RankCut Require Import Arithmetic Kernel Geometry Hierarchy.
Import FirstOrder FunctionalSyntax ListNotations.
Definition iffH p q := andH(arr p q)(arr q p).
Definition rows x h y k j r := iffH(edge j r x h)(edge j r y k).
Definition same := all 4(all 5(arr(named 4 5)(rows 2 3 0 1 4 5))).
Definition identity := andH(eqv 2 0)(eqv 3 1).
Definition law := iffH identity same.
Lemma observe H :seq H same ->seq H(named 12 13)->seq H(rows 2 3 0 1 12 13).
Proof. intros all_rows nm;apply(mp _ (named 12 13));[|exact nm].
 apply(takeAll _ 5 13 (arr(named 12 5)(rows 2 3 0 1 12 5)));[reflexivity|].
 apply(takeAll _ 4 12 (all 5(arr(named 4 5)(rows 2 3 0 1 4 5))));[reflexivity|exact all_rows]. Qed.
Local Ltac separate a h b k forward :=
 open_record a h k;
 insert(leq k 13);[apply(witness_floor _ 9 a h 12 13 b k);hyp|];
 insert(rows 2 3 0 1 12 13);[apply observe;hyp|];
 insert(edge 12 13 b k);[apply(mp _ (edge 12 13 a h));[
 first [forward;hyp]|apply(witness_edge _ 9 a h);hyp]|];
 apply(absurd_order _ b k 12 13);[hyp|apply to_full;apply(from_edge _ 12 13 b k);hyp|hyp].
Lemma no_above :seq [same;named 2 3;named 0 1] (never(less 1 3)).
Proof. assume;separate 2 3 0 1 ltac:(apply(hleft _ _ (arr(edge 12 13 0 1)(edge 12 13 2 3)))). Qed.
Lemma no_below :seq [same;named 2 3;named 0 1] (never(less 3 1)).
Proof. assume;separate 0 1 2 3 ltac:(apply(hright _ (arr(edge 12 13 2 3)(edge 12 13 0 1)))). Qed.
Theorem equal_rank :seq [same;named 2 3;named 0 1] (eqv 3 1).
Proof.
 intros n v;apply Boundary.antisymmetric;[eapply order_rank;apply (mem _ (named 0 1));cbn;auto| |].
 - apply(reverse_order _ 0 1 3);[hyp|apply no_above].
 - apply(reverse_order _ 2 3 1);[hyp|apply no_below].
Qed.
Print Assumptions equal_rank.
