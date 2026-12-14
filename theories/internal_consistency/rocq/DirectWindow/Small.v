(** The five fields are the root, the selected result and its three premise
    positions. At arities below three the absent positions read as true.
    The third position also supports the conjunction of a longer suffix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWindow Require Import Order Frontier Proposition Sheet Ports Specialize GroundTerms Fold.
Import Core CommonCodes Structural ListNotations.
Definition body ordered := contract (Frontier.methods ordered)(col 0).
Definition classifier ordered := signature 5 (body ordered).
Definition proof_rows := map instruction (Frontier.methods true).
Definition replay : proof [] (body true).
Proof.
 apply(discharge proof_rows (col 0)).
 apply (elim _ (col 1));[exact(index proof_rows 0 ltac:(vm_compute;lia))|].
 apply (elim _ (col 4));[|exact(index proof_rows 4 ltac:(vm_compute;lia))].
 apply (elim _ (col 3));[|exact(index proof_rows 3 ltac:(vm_compute;lia))].
 apply (elim _ (col 2));[exact(index proof_rows 1 ltac:(vm_compute;lia))|exact(index proof_rows 2 ltac:(vm_compute;lia))].
Defined.
Definition witness := proj1_sig(observation 5 _ replay).
Theorem typed : Typed ε witness (classifier true).
Proof. apply(proj2_sig(observation 5 _ replay)). Qed.
Theorem formed ordered : Typed ε (classifier ordered)(𝓤 3).
Proof. destruct ordered;apply(signature_formed 5). Qed.
Definition instantiate bs ws (live:0<length bs) (rows:forall w,In w ws -> yes bs w) :
 built ε(Arrow(classifier(scan(length bs)ws))(truth(bits_entry bs 0))).
Proof.
 pose(a:=body(scan(length bs)ws));pose(K:=signature 5 a);pose(G:=ε & K).
 pose(b:=view bs ws).
 assert(given:Typed G V0(lift_closed(signature(length b)a))).
 { change(Typed G V0(@lift_closed 1 K));rewrite lift_closed_shift,lift_closed_zero;apply(tV G fzero). }
 pose proof(at_table G b _ V0 given)as tab.
 destruct(fill (Frontier.methods(scan(length bs)ws)) b _ G (col 0) _ (admission bs ws live rows) tab)as [z hz].
 exists(lam K z);apply(tLam(formed _)).
 change(Typed G z (@lift_closed 1(truth(bits_entry bs 0)))) in hz.
 rewrite lift_closed_shift,lift_closed_zero in hz;exact hz.
Defined.
Print Assumptions typed.
Print Assumptions formed.
Print Assumptions instantiate.
