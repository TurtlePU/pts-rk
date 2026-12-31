From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixPositiveErase RadixRAMTrie RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma owned_sub {S A B:Set}(p:S->bool)(a:S->nat)cap(f:A->term S B)t:RadixPositiveErase.owned p a cap t=true->RadixPositiveErase.owned p a cap(sub_term f t)=true.
Proof. induction t using terms;[discriminate|cbn [RadixPositiveErase.owned sub_term];rewrite length_map,!andb_true_iff;intros[[[P C] N] Kids];repeat first[assumption|split];clear N;induction H;[reflexivity|cbn [map forallb]in *;apply andb_true_iff in Kids as[X Rest];rewrite(H X),(IHForall Rest);reflexivity]]. Qed.
Lemma lift {S T A:Set}(i:S->T)(p:S->bool)(pt:T->bool)(a:S->nat)(at_:T->nat)cap(t:term S A):
 (forall s,pt(i s)=p s)->(forall s,at_(i s)=a s)->RadixPositiveErase.owned p a cap t=true->RadixPositiveErase.owned pt at_ cap(rename i t)=true.
Proof. intros P Ar;rewrite(@RadixPositiveErase.relabel_owned _ _ _ i p pt a at_ cap P Ar);auto. Qed.
Lemma weaken {S A:Set}p a lim cap(t:term S A):lim<=cap->RadixPositiveErase.owned p a lim t=true->RadixPositiveErase.owned p a cap t=true.
Proof. intro Limit;induction t using terms;[discriminate|cbn [RadixPositiveErase.owned];rewrite !andb_true_iff,!Nat.leb_le;intros[[[P C] N] Kids];repeat first[assumption|split];[lia|];clear N;induction H;[reflexivity|cbn [forallb]in *;apply andb_true_iff in Kids as[X Rest];rewrite(H X),(IHForall Rest);reflexivity]]. Qed.
Section Data.
Context {S A:Set}(p:S->bool)(a:S->nat).
Local Abbreviation clean:=(@RadixPositiveErase.owned S A p a 4).
Lemma leaf s:p s=true->a s=0->clean(node s[])=true. Proof. intros P Ar;cbn [RadixPositiveErase.owned length forallb];now rewrite P,Ar. Qed.
Lemma one s x:p s=true->a s=1->clean x=true->clean(node s[x])=true. Proof. intros P Ar X;cbn [RadixPositiveErase.owned length forallb];now rewrite P,Ar,X. Qed.
Lemma two s x y:p s=true->a s=2->clean x=true->clean y=true->clean(node s[x;y])=true. Proof. intros P Ar X Y;cbn [RadixPositiveErase.owned length forallb];now rewrite P,Ar,X,Y. Qed.
Lemma three s x y z:p s=true->a s=3->clean x=true->clean y=true->clean z=true->clean(node s[x;y;z])=true. Proof. intros P Ar X Y Z;cbn [RadixPositiveErase.owned length forallb];now rewrite P,Ar,X,Y,Z. Qed.
Lemma four s x y z t:p s=true->a s=4->clean x=true->clean y=true->clean z=true->clean t=true->clean(node s[x;y;z;t])=true.
Proof. intros P Ar X Y Z T0;cbn [RadixPositiveErase.owned length forallb];now rewrite P,Ar,X,Y,Z,T0. Qed.
End Data.
Lemma bits {A:Set}bs:RadixPositiveErase.owned RadixPorts.positive RadixPorts.aux 4(@RadixPorts.bits A bs)=true.
Proof. induction bs;[apply leaf;reflexivity|apply one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma memory_word {A:Set}bs:RadixPositiveErase.owned RadixRAMTrie.pos RadixRAMTrie.aux 4(@RadixRAMTrie.word A bs)=true.
Proof. induction bs;[apply leaf;reflexivity|apply one;[reflexivity|reflexivity|apply IHbs]]. Qed.
Lemma memory_value {A:Set}v:RadixPositiveErase.owned RadixRAMTrie.pos RadixRAMTrie.aux 4(@RadixRAMTrie.payload A v)=true.
Proof. destruct v as[[id arg]e];apply two;[reflexivity|reflexivity|apply memory_word|apply memory_word]. Qed.
Theorem trie {A:Set}t:RadixPositiveErase.owned RadixRAMTrie.pos RadixRAMTrie.aux 4(@RadixRAMTrie.store A t)=true.
Proof. induction t;[apply leaf;reflexivity|apply one;[reflexivity|reflexivity|apply memory_value]|apply two;[reflexivity|reflexivity|apply IHt1|apply IHt2]]. Qed.
Print Assumptions trie.
