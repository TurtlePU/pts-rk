From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix.
Import ListNotations.

Definition target k:=match k with column op=>port op|summed _ p=>p|searched _ _ _ _ p=>p end.
Lemma unchanged k p s:target k<>p->forall i,step k s p i=s p i.
Proof. destruct k;intros E i;cbv beta iota zeta delta [step update assign target] in *;now rewrite (proj2 (Nat.eqb_neq _ _) E). Qed.
Lemma retained ks p: Forall (fun k=>target k<>p) ks->forall s i,semantics ks s p i=s p i.
Proof. induction 1;intros s i;[reflexivity|cbn [semantics];rewrite IHForall,unchanged by auto;reflexivity]. Qed.
Definition interval lo hi ks:=Forall (fun k=>lo<=target k<=hi) ks.
Lemma outside lo hi ks p:interval lo hi ks->(p<lo \/hi<p)->forall s i,semantics ks s p i=s p i.
Proof. intros Valid P;apply retained;unfold interval in Valid;apply Forall_forall;intros k K;apply Forall_forall with (x:=k) in Valid;auto;lia. Qed.
