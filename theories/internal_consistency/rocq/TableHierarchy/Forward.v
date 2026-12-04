From Stdlib Require Import List.
From Uniform Require Import Language.
From TableHierarchy Require Import Check Sequent Language Rules.
Import ListNotations.
Definition frame := small 81 :: small 80 :: map expand clauses.
Ltac open_at i j p X := lazymatch goal with |- says ?H ?q =>
 eapply (open_some H i j p q X);[reflexivity|reflexivity|reflexivity|reflexivity|] end.
Ltac open_fact p j := lazymatch goal with |- says ?H ?q =>
 let P:=eval hnf in p in lazymatch P with some_ ?i ?body =>
 let X:=constr:(ltac:(from_context) : says H p) in open_at i j body X end end.
Ltac find_row source xs j := lazymatch goal with |- says ?H ?q=>
 let X:=on_args H source xs in lazymatch type of X with says _ ?t=>
 let P:=eval hnf in t in lazymatch P with some_ ?i ?body=>open_at i j body X end end end.
Lemma qpair H p q : says H p -> says H q -> says H (both p q).
Proof. apply Sequent.pair. Qed.
Ltac invoke source xs := lazymatch goal with |- says ?H _=>let X:=horn H source xs in exact X end.
Ltac put_at j := lazymatch goal with |- says ?H ?p =>let P:=eval hnf in p in lazymatch P with some_ ?i ?body =>
 eapply (write H i j body);[|from_context|reflexivity|reflexivity] end end.

Theorem forward : says frame (arr lhs rhs).
Proof.
 apply assume_imp,assume_imp. open_fact lhs 86.
 find_row win_total [81;80] 87. find_row v_total [87] 88.
 eapply (Rules.cut _ (both (mem 87 81)(Check.sub 80 88)));[invoke high_yes [81;80;86;87;88]|].
 lazymatch goal with |- says ?H _=>let X:=on_args H (every 82 (no member_body)) [87] in
   eapply apply_imp;[exact X|] end.
 apply hpair;[from_context|]. apply intro_all;[reflexivity|]. apply assume_imp.
 put_at 88. apply qpair;[from_context|]. invoke sub_yes [80;88;83].
Qed.
Print Assumptions forward.
