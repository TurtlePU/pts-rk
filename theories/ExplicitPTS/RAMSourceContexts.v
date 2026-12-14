From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits PRAMPatternRules.
Import ListNotations.
Fixpoint shift k t:=match t with Wire i=>Wire(k+i)|Nil=>Nil|Blank=>Blank
 |Bit b x=>Bit b(shift k x)|Leaf x=>Leaf(shift k x)|Cell x y=>Cell(shift k x)(shift k y)|Fork x y=>Fork(shift k x)(shift k y)
 |LeftFrame x y=>LeftFrame(shift k x)(shift k y)|RightFrame x y z=>RightFrame(shift k x)(shift k y)(shift k z)
 |LastFrame x=>LastFrame(shift k x) end.
Lemma shift_plug t:forall pre env,plug(pre++env)(shift(length pre)t)=plug env t.
Proof. induction t;intros;cbn [shift plug];try congruence;rewrite app_nth2 by lia;f_equal;lia. Qed.
Lemma shift_wires t k:wires(shift k t)=map (Nat.add k)(wires t).
Proof. induction t;cbn [shift wires map];rewrite ?IHt,?IHt1,?IHt2,?IHt3,?map_app;reflexivity. Qed.
Definition retain tag k t:=packed tag(map Wire(seq 0 k)++[shift k t]).
Definition wrap tag k (p:patch):patch:=(retain tag k(fst p),retain tag k(snd p)).
Lemma lookup_seq {A}(xs:list A) env (d:A):map(fun i=>nth i(xs++env)d)(seq 0(length xs))=xs.
Proof.
 induction xs;[reflexivity|cbn [length List.app seq map nth] in *;rewrite <-seq_shift,map_map;f_equal;exact IHxs].
Qed.
Lemma retain_plug tag p pre env:plug(pre++env)(retain tag(length pre)p)=packed tag(pre++[plug env p]).
Proof.
 unfold retain;rewrite packed_plug,map_app,map_map;cbn [map plug];rewrite shift_plug,lookup_seq;reflexivity.
Qed.
Lemma retain_wires tag k p:wires(retain tag k p)=seq 0 k++map(Nat.add k)(wires p).
Proof.
 unfold retain;rewrite wire_packed,flat_map_app;cbn [flat_map];rewrite shift_wires,app_nil_r;f_equal.
 induction(seq 0 k);cbn;congruence.
Qed.
Lemma disjoint k l:NoDup l->NoDup(seq 0 k++map (Nat.add k)l).
Proof.
 intro N;apply NoDup_app;[apply seq_NoDup|apply NoDup_map_NoDup_ForallPairs;[intros a b _ _ E;lia|exact N]|].
 intros i A B;apply in_seq in A;apply in_map_iff in B as [j [E _]];lia.
Qed.
Lemma wrapped_linear tag k p:linear p->linear(wrap tag k p).
Proof.
 intros [Perm N];unfold wrap,linear;cbn [fst snd];rewrite !retain_wires;split.
 - apply Permutation_app_head,Permutation_map,Perm.
 - apply disjoint,N.
Qed.
Lemma wrap_image tag pre p x y:realizes p x y->realizes(wrap tag(length pre)p)(packed tag(pre++[x]))(packed tag(pre++[y])).
Proof. intros [env [A B]];exists(pre++env);unfold wrap;cbn [fst snd];rewrite !retain_plug,A,B;auto. Qed.
Definition covered (stock:list patch) x y:=x=y \/exists p,In p stock /\realizes p x y.
Lemma capture stock tag pre x y:covered stock x y->
 covered(map(wrap tag(length pre))stock)(packed tag(pre++[x]))(packed tag(pre++[y])).
Proof. intros [->|[p [P E]]];[left;reflexivity|right;exists(wrap tag(length pre)p);split;[now apply in_map|now apply wrap_image]]. Qed.
Inductive path (stock:list patch):tree->nat->tree->Prop:=
|stay x:path stock x 0 x|fire x z y n p:In p stock->realizes p x y->path stock y n z->path stock x(S n)z.
Lemma precedes stock x y z N:covered stock x y->(exists n,n<=N /\path stock y n z)->exists n,n<=S N /\path stock x n z.
Proof. intros [->|[p [In Eq]]] [n [Nn P]];[exists n;split;[lia|exact P]|exists(S n);split;[lia|eapply fire;eassumption]]. Qed.
Lemma joined stock x n y:path stock x n y->forall m z,path stock y m z->path stock x(n+m)z.
Proof. induction 1;intros;cbn [Nat.add];eauto using path. Qed.
Lemma lift_path old x n y:path old x n y->forall stock,incl old stock->path stock x n y.
Proof. induction 1;intros;[constructor|eapply fire;[eauto|eassumption|auto]]. Qed.
Lemma wrapped_path stock x n y:path stock x n y->forall tag pre,
 path(map(wrap tag(length pre))stock)(packed tag(pre++[x]))n(packed tag(pre++[y])).
Proof. induction 1;intros;[constructor|eapply fire;[apply in_map;exact H|apply wrap_image,H0|apply IHpath]]. Qed.
