From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetCircuitSymbols NetCircuitGraph RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortBox RAMPortForeign.
Import ListNotations.
Set Universe Polymorphism.
Definition agrees {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B):=forall i,k(f i)=var(h i).
Lemma data_map {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B)x:agrees f k h->sub_term k(data f x)=data h x.
Proof. intro H;unfold data;rewrite sub_data;induction x;cbn [datum sub_term map] in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3;try reflexivity;apply H. Qed.
Lemma code_map {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B)p:agrees f k h->sub_term k(code f p)=code h p.
Proof. intro H;induction p as [g|p L q R|p L q R];[destruct g| | ];cbn [code NetCircuitSymbols.program sub_term map] in *;try congruence;try reflexivity;
 change (sub_term k(datum(fun i=>var(f i))(NetBits.stream bits)))with(sub_term k(data f(NetBits.stream bits)));now rewrite(data_map f k h _ H). Qed.
Lemma lift_agree {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B):agrees f k h->agrees(fun i=>Some(f i))(up k)(fun i=>Some(h i)).
Proof. intros H i;cbn [up];now rewrite H. Qed.
Lemma box_map {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B)t o:agrees f k h->sub_graph k(box Native f t o)=box Native h t(sub_term k o).
Proof. intro H;unfold box;cbn [sub_graph sub_term up];rewrite raised,(renamed_body Native f t),(renamed_body Native h t),graph_comp;f_equal;f_equal;apply graph_ext;intros [i|];cbn [option_map sub_term up];[rewrite H;reflexivity|reflexivity]. Qed.
Lemma native_map {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B)sh t o:agrees f k h->sub_graph k(native f sh t o)=native h sh t(sub_term k o).
Proof. intro H;destruct t;[|cbn [native];rewrite(box_map _ _ _ _ _ H);reflexivity..];cbn [native sub_graph sub_term map];f_equal;f_equal;rewrite map_map;apply map_ext;intro x;apply data_map,H. Qed.
Theorem bind {A B:Set}(f:nat->A)(k:A->term symbol B)(h:nat->B)m o:agrees f k h->sub_graph k(machine f m o)=machine h m(sub_term k o).
Proof. revert A B f k h o;induction m as [x|p x|sh t|p m IH|p q x|l L r R|x m IH];intros A B f k h o H;cbn [machine NetCircuitPortTable.value NetCircuitPortTable.launch sub_graph sub_term map];rewrite ?(code_map f k h _ H),?(data_map f k h _ H);try reflexivity.
 - now apply native_map.
 - rewrite(IH _ _ _ k h _ H);cbn [sub_term map];now rewrite(code_map f k h _ H).
 - erewrite L,R by(apply lift_agree,H);cbn [sub_term map up];now rewrite raised.
 - rewrite(IH _ _ _ k h _ H);cbn [sub_term map];now rewrite(data_map f k h _ H). Qed.
