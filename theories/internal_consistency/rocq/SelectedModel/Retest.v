(** The enriched stopping case still occurs on the cofinal sequence which
    refuted the former hierarchy. The split structures validate finite sets
    of R axioms eventually; the threshold depends on the deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From RankCountermodel Require Split Cofinal Cutoff Eventual.
From ModelChoice Require Virtual.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation point := Split.canonical.
Definition admitted (L:Virtual.condition) N i :=
 Split.sat N Split.origin (Virtual.good L (numeral i)).
Lemma truth_at L N (t:term 0) :
 Split.sat N (fin_match (Split.eval N Split.origin t) Split.origin) (Virtual.good L (variable fzero))
 <-> Split.sat N Split.origin (Virtual.good L t).
Proof.
 rewrite <-Eventual.at_term. unfold instantiate;now rewrite Virtual.good_sub.
Qed.
Lemma either (dne:Eventual.dne) (A:Prop) : A \/ ~A.
Proof. apply dne;tauto. Qed.
Lemma first_failure (dne:Eventual.dne) (P:nat->Prop) j : P 0 -> ~P j ->
 exists i,i<j /\ P i /\ ~P(S i).
Proof.
 induction j;intros start end_;[contradiction|].
 destruct(either dne(P j));[exists j;auto|].
 destruct(IHj start H)as [i [? rest]];exists i;split;auto;lia.
Qed.
Theorem cofinal L (standard:Virtual.standard L) :
 exists K, forall k, K<k -> Eventual.dne -> Split.sat (Cofinal.code k) Split.origin (Virtual.stopped L).
Proof.
 pose proof(Virtual.all_standard L standard 0 [] 0)as start.
 destruct(Eventual.soundness _ _ start) as [K ok];exists K;intros k past dne.
 set (N:=Cofinal.code k).
 assert(z:admitted L N 0).
 { apply(ok N);[unfold N;pose proof(Cofinal.past k);lia|assumption|intros B bad;inversion bad]. }
 assert(stop:~admitted L N N).
 { intros [h _];apply Cutoff.good in h;rewrite Split.num in h;change(N<N)in h;lia. }
 destruct(first_failure dne (admitted L N) N z stop)as[i [_ [good bad]]].
 exists(point i). split.
 - pose proof (truth_at L N (numeral i))as H;rewrite Split.num in H;exact(proj2 H good).
 - intro next. apply bad.
   pose proof(Eventual.at_term N Split.origin (Virtual.good L (successor(variable fzero)))(numeral i))as H.
   rewrite Split.num in H;unfold instantiate in H;rewrite Virtual.good_sub in H;exact(proj2 H next).
Qed.
Theorem exercised L (standard:Virtual.standard L) (A:formula 0)
 (checked:derives [] (implication(Virtual.stopped L)A)) :
 exists K,forall k,K<k->Eventual.dne->
 Split.sat (Cofinal.code k) Split.origin (Virtual.stopped L) /\ Split.sat (Cofinal.code k) Split.origin A.
Proof.
 destruct(cofinal L standard)as[k0 fires],(Eventual.soundness _ _ checked)as[k1 sound];
 exists(Nat.max k0 k1);intros k enough dne;pose proof(fires k ltac:(lia) dne)as st;split;[exact st|].
 exact(sound (Cofinal.code k) ltac:(pose proof(Cofinal.past k);lia) dne Split.origin ltac:(intros p h;inversion h) st).
Qed.
Print Assumptions cofinal.
Print Assumptions exercised.
