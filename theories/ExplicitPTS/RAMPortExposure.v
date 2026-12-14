From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetPortSymbols RAMPortGraph RAMPortAlgebra NetPortNative.
Import ListNotations.
Set Universe Polymorphism.
Lemma raised_cell {A}(f:nat->term symbol A)t:cell(fun i=>raise(f i))t=raise(cell f t).
Proof. unfold raise;induction t;cbn [cell sub_term map];congruence. Qed.
Lemma roots_raised {S A}(t:term S A):root_names(raise t)=map Some(root_names t).
Proof. destruct t;reflexivity. Qed.
Fixpoint frontier {A}(f:nat->term symbol A)t:list A:=match t with Done _=>[]|NetControl.Job _ x _=>root_names(cell f x)
 |Wait _ t|Waiting _ _ t=>frontier f t|Join _ l r=>frontier f l++frontier f r end.
Definition outlet {S A}(t:task)(o:term S A):=match t with Done _=>root_names o|_=>[]end.
Lemma lift_front {A}(f:nat->term symbol A)t:frontier(fun i=>raise(f i))t=map Some(frontier f t).
Proof. induction t;cbn [frontier map];now rewrite ?raised_cell,?roots_raised,?IHt,?IHt1,?IHt2,?map_app. Qed.
Lemma node_outlet {S A}(t:task)(s:S)(xs:list(term S A)):outlet t(node s xs)=[]. Proof. destruct t;reflexivity. Qed.
Lemma outlet_hidden {S A}t:unbind(@outlet S(option A)t(var None))=[]. Proof. destruct t;reflexivity. Qed.
Lemma root_interface {A}(f:nat->term symbol A)t o:root_wires(drawing f t o)=frontier f t++outlet t o.
Proof. revert A f o;induction t;intros A f o;cbn [drawing root_wires root_names frontier outlet List.app];rewrite ?IHt,?IHt1,?IHt2,?node_outlet,?app_nil_r;try reflexivity.
 now rewrite !lift_front,!unbind_app,!slots_raised,outlet_hidden,app_nil_r. Qed.
Lemma outlet_once {S A}t:occurrences(@outlet S(option A)t(var None))<=1. Proof. destruct t;cbn;lia. Qed.
Theorem visible {A}(f:nat->term symbol A)t o:exposed(drawing f t o).
Proof. revert A f o;induction t;intros A f o;cbn [drawing exposed];auto. split;[split;auto|].
 cbn [root_wires];rewrite !root_interface,!node_outlet,!lift_front,!app_nil_r,!none_app,!none_raised;apply outlet_once. Qed.
Fixpoint weight {A}(w:A->nat)xs:=match xs with []=>0|a::xs=>w a+weight w xs end.
Definition count_at {A}(w:A->nat)(v:option A):=match v with None=>0|Some a=>w a end.
Lemma amount_app {A}(w:A->nat)l r:weight w(l++r)=weight w l+weight w r. Proof. induction l;cbn;lia. Qed.
Lemma projected {A}(w:A->nat)xs:weight w(unbind xs)=weight(count_at w)xs.
Proof. unfold unbind;induction xs as [|[a|]xs IH];cbn [flat_map count_at weight List.app];lia. Qed.
Lemma raised_weight {A}(w:A->nat)xs:weight(count_at w)(map Some xs)=weight w xs.
Proof. induction xs;cbn;lia. Qed.
Definition packet {A}(w:A->nat)(f:nat->term symbol A)xs:=weight w(flat_map(fun x=>RAMPortGraph.names(cell f x))xs).
Lemma packet_app {A}(w:A->nat)(f:nat->term symbol A)xs ys:packet w f(xs++ys)=packet w f xs+packet w f ys.
Proof. unfold packet;rewrite flat_map_app,amount_app;reflexivity. Qed.
Lemma lift_packet {A}(w:A->nat)(f:nat->term symbol A)xs:packet(count_at w)(fun i=>raise(f i))xs=packet w f xs.
Proof. induction xs;[reflexivity|];unfold packet in *;cbn [flat_map];now rewrite !amount_app,raised_cell,wires_raised,raised_weight,IHxs. Qed.
Lemma packed_names {A}(f:nat->term symbol A)xs:flat_map RAMPortGraph.names(map(cell f)xs)=flat_map(fun x=>RAMPortGraph.names(cell f x))xs.
Proof. induction xs;cbn;congruence. Qed.
Theorem wire_interface {A:Set}(w:A->nat)(f:nat->term symbol A)t o:
 weight w(free_names(drawing f t o))=packet w f(roots t)+weight w(RAMPortGraph.names o).
Proof. revert A w f o;induction t;intros A w f o;cbn [drawing free_names roots RAMPortGraph.names];rewrite ?IHt,?packet_app,?projected,?amount_app,?IHt1,?IHt2;
 rewrite ?flat_map_app,?packed_names,?lift_packet;cbn [flat_map RAMPortGraph.names];rewrite ?app_nil_r,?amount_app,?wires_raised,?raised_weight;
 cbn [count_at weight];unfold packet;cbn [flat_map];rewrite ?amount_app;try lia. all:rewrite flat_map_app,packed_names,amount_app;cbn [flat_map];rewrite app_nil_r;lia. Qed.
Definition bound_weight {A}(x:option A):=match x with None=>1|_=>0 end.
Lemma weight_occ {A}(xs:list(option A)):weight bound_weight xs=occurrences xs.
Proof. unfold occurrences;induction xs as [|[a|]xs IH];cbn [filter length bound_weight weight];lia. Qed.
Lemma no_bound_packet {A}(f:nat->term symbol A)xs:packet bound_weight(fun i=>raise(f i))xs=0.
Proof. induction xs;[reflexivity|];unfold packet in *;cbn [flat_map];rewrite amount_app,raised_cell,wires_raised,weight_occ,none_raised,IHxs;reflexivity. Qed.
Lemma fresh_output {A}(f:nat->term symbol A)t:occurrences(free_names(drawing(fun i=>raise(f i))t(var None)))=1.
Proof. rewrite <-weight_occ,wire_interface,no_bound_packet;reflexivity. Qed.
Theorem internal_wires {A}(f:nat->term symbol A)t o:bound_linear(drawing f t o).
Proof. revert A f o;induction t;intros A f o;cbn [drawing bound_linear];auto. split;[split;auto|].
 cbn [free_names];rewrite none_app,fresh_output,<-weight_occ,wire_interface,no_bound_packet;cbn [RAMPortGraph.names flat_map];rewrite app_nil_r,wires_raised;
 cbn [weight bound_weight List.app];rewrite weight_occ,none_raised;reflexivity. Qed.
