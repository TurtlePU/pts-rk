From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixChoiceBuild RadixChoiceSource RadixResolveWords.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma closed_sub {S A:Set}(t:term S A):names t=[]->forall f,sub_term f t=t.
Proof. induction t using terms;[discriminate|];intros Closed f;cbn[sub_term];f_equal;cbn[names]in Closed.
 induction H as[|a xs P IH Rs];[reflexivity|];cbn[flat_map]in Closed;apply app_eq_nil in Closed as[L R];cbn[map];now rewrite(P L f),(Rs R). Qed.
Lemma inert {S T A:Set}(i:S->T)(f:A->term T A)(t:term S A):names t=[]->sub_term f(rename i t)=rename i t.
Proof. intro H;apply closed_sub;rewrite free_port;exact H. Qed.
Lemma rawword {A:Set} k bs:names(@RadixChoiceWords.rawword A k bs)=[].
Proof. induction bs;[reflexivity|change(names(@RadixChoiceWords.rawword A k bs)++[]= []);now rewrite IHbs]. Qed.
Lemma choicekey {A:Set} k:names(@RadixChoiceIndex.key A k)=[].
Proof. destruct k;[change(names(@RadixChoiceWords.rawword A RadixChoicePorts.KeyWord l)++[]= []);now rewrite rawword|reflexivity]. Qed.
Lemma choice_rows {A:Set} f xs:names(@RadixChoiceIndex.rows A f xs)=[].
Proof. induction xs as[|[k n]xs IH];[reflexivity|];cbn[RadixChoiceIndex.rows RadixChoicePorts.r names flat_map];unfold RadixChoiceWords.field;rewrite choicekey,rawword,IH;reflexivity. Qed.
Lemma owners {A:Set} f xs:names(@RadixChoiceBuild.owners A f xs)=[].
Proof. induction xs as[|[[p e]rs]xs IH];[reflexivity|];cbn[RadixChoiceBuild.owners RadixChoicePorts.r names flat_map];unfold RadixChoiceWords.field;rewrite !rawword,choice_rows,IH;reflexivity. Qed.
Lemma trie_word {A:Set} bs:names(@RadixRAMTrie.word A bs)=[].
Proof. induction bs;[reflexivity|change(names(@RadixRAMTrie.word A bs)++[]= []);now rewrite IHbs]. Qed.
Lemma trie_payload {A:Set} entry:names(@RadixRAMTrie.payload A entry)=[].
Proof. destruct entry as[[s a]v];cbn[RadixRAMTrie.payload names flat_map];rewrite !trie_word;reflexivity. Qed.
Lemma trie {A:Set} t:names(@RadixRAMTrie.store A t)=[].
Proof. induction t as[|a|l L r R];[reflexivity|change(names(@RadixRAMTrie.payload A a)++[]= []);now rewrite trie_payload|
 change(names(@RadixRAMTrie.store A l)++names(@RadixRAMTrie.store A r)++[]= []);now rewrite L,R]. Qed.
Lemma store {A:Set} t:names(@RadixChoiceWords.store A t)=[].
Proof. unfold RadixChoiceWords.store;rewrite free_port;apply trie. Qed.
Lemma mword {A:Set} bs:names(@RadixChoiceWords.mw A bs)=[].
Proof. unfold RadixChoiceWords.mw;rewrite free_port;apply trie_word. Qed.
Lemma word {A:Set} k bs:names(@RadixResolveWords.word A k bs)=[].
Proof. induction bs;[reflexivity|change(names(@RadixResolveWords.word A k bs)++[]= []);now rewrite IHbs]. Qed.
Definition to_forest s:=match s with RadixChoicePorts.Raw d=>RadixChoiceSource.forest d|_=>RadixForestPorts.C RadixForestPorts.Empty end.
Lemma dirs {A:Set} f rs pin entries:names(@RadixForestCatalog.dirs A f rs pin entries(RadixForestPorts.c RadixForestPorts.Empty[]))=[].
Proof. pose proof(@RadixChoiceSource.directory RadixForestPorts.label A (fun x=>x) to_forest (fun d=>eq_refl)f rs pin entries)as T;apply(f_equal (@names _ _))in T;rewrite !free_port in T;rewrite T;apply owners. Qed.
Print Assumptions dirs.
