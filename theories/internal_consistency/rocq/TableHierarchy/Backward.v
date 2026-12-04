From Stdlib Require Import List.
From Uniform Require Import Language.
From TableHierarchy Require Import Check Sequent Language Rules Forward.
Import ListNotations.

Theorem backward : says frame (arr rhs lhs).
Proof.
 apply assume_imp,contra.
 eapply (apply_imp _ (every 82(no member_body)) bottom);[from_context|].
 apply intro_all;[reflexivity|]. apply assume_imp.
 eapply (Rules.cut _ (mem 82 81));[apply (hleft _ _ subset);from_context|].
 eapply (Rules.cut _ subset);[apply (hright _ (mem 82 81) _);from_context|].
 find_row v_total [81] 86. find_row v_total [82] 88.
 eapply (Rules.cut _ (Check.sub 80 88)).
 - apply contra. find_row bad_total [80;88] 89.
   eapply (Rules.cut _ (both (mem 89 80)(no(mem 89 88))));[invoke sub_no [80;88;89]|].
   eapply (Rules.cut _ (some_ 84 (both (vh 82 84)(mem 89 84)))).
   + eapply (apply_imp _ (mem 89 80) _);[|from_context].
     lazymatch goal with |- says ?H _=>let X:=on_args H subset [89] in exact X end.
   + open_fact (some_ 84 (both (vh 82 84)(mem 89 84))) 90.
     eapply (apply_imp _ (mem 89 88) bottom);[from_context|].
     apply (replace_member _ 89 90 88);[invoke v_function [82;90;88]|from_context].
 - eapply (apply_imp _ lhs bottom);[from_context|].
   put_at 86. apply qpair;[from_context|]. invoke high_back [81;80;86;82;88].
Qed.
Print Assumptions backward.
