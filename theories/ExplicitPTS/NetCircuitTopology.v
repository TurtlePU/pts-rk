From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetPortNative NetPortDrawing NetCircuitSymbols NetCircuitPortTable NetCircuitGraph PRAMCircuitLocal RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortExposure RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Definition src {A:Set}(f:nat->A):nat->term NetPortSymbols.symbol A:=fun i=>var(f i).
Fixpoint roots {A:Set}(f:nat->A)(m:NetCircuit.machine):list A:=match m with External _ t=>frontier(src f)t|Unpack _ _ x=>root_names(data f x)|After _ n|GotLeft _ n=>roots f n|Forked l r=>roots f l++roots f r|_=>[] end.
Definition out {A:Set}m(o:term NetCircuitSymbols.symbol A):=match m with Return _=>root_names o|_=>[]end.
Lemma src_up {A:Set}(f:nat->A):src(fun i=>Some(f i))=(fun i=>raise(src f i)). Proof. reflexivity. Qed.
Lemma augmented {A:Set}(f:nat->A)m:roots(fun i=>Some(f i))m=map Some(roots f m).
Proof. induction m;cbn [roots];try reflexivity;rewrite ?src_up,?lift_front,?IHm,?IHm1,?IHm2,?map_app;try reflexivity;rewrite <-data_raise,roots_raised;reflexivity. Qed.
Lemma at_node {A:Set}m s (fs:list(term NetCircuitSymbols.symbol A)):out m(node s fs)=[]. Proof. destruct m;reflexivity. Qed.
Lemma at_wire {A:Set}m:unbind(out m(@var NetCircuitSymbols.symbol(option A) None))=[]. Proof. destruct m;reflexivity. Qed.
Lemma at_once {A:Set}m:occurrences(out m(@var NetCircuitSymbols.symbol(option A) None))<=1. Proof. destruct m;cbn;lia. Qed.
Lemma box_roots {A:Set}(f:nat->A)sh t o:root_wires(box Native f t(node(Receive sh)[o]))=frontier(src f)t.
Proof. unfold box,body;cbn [root_wires root_names raise sub_term List.app];rewrite visible_roots,root_interface;change(fun i=>@var NetPortSymbols.symbol _ (Some(f i)))with(fun i=>raise(src f i));rewrite lift_front;change(unbind(map Some(frontier(src f)t)++outlet t(@var NetPortSymbols.symbol(option A)None))=frontier(src f)t);rewrite unbind_app,slots_raised,outlet_hidden,app_nil_r;reflexivity. Qed.
Lemma external_roots {A:Set}(f:nat->A)sh t o:root_wires(native f sh t o)=frontier(src f)t.
Proof. destruct t;[reflexivity|..];apply box_roots. Qed.
Lemma interface {A:Set}(f:nat->A)m o:root_wires(machine f m o)=roots f m++out m o.
Proof. revert A f o;induction m;intros A f o;cbn [machine roots out root_wires root_names NetCircuitPortTable.value NetCircuitPortTable.launch List.app];rewrite ?IHm,?IHm1,?IHm2,?at_node,?app_nil_r;try reflexivity.
 - destruct p;reflexivity.
 - apply external_roots.
 - rewrite !augmented,!unbind_app,!slots_raised,at_wire,app_nil_r;reflexivity. Qed.
Lemma visible {A:Set}(f:nat->A)m o:exposed(machine f m o).
Proof. revert A f o;induction m;intros A f o;cbn [machine exposed NetCircuitPortTable.value NetCircuitPortTable.launch];auto.
 - destruct job;[exact I|..];apply open_box;discriminate.
 - split;[split;auto|];cbn [root_wires];rewrite !interface,at_node,app_nil_r,!augmented,!none_app,!none_raised;apply at_once. Qed.
Fixpoint payload m:=match m with Return x|Begin _ x|Unpack _ _ x=>[x]|External _ t=>NetNativeRules.roots t|After _ n=>payload n|Forked l r=>payload l++payload r|GotLeft x r=>x::payload r end.
Lemma data_names {A:Set}(f:nat->A)x:RAMPortGraph.names(data f x)=RAMPortGraph.names(cell(src f)x).
Proof. replace(data f x)with(rename Native(cell(src f)x))by(apply(NetCircuitSymbols.foreign(src f)x));apply free_port. Qed.
Lemma literal_names {A:Set}(f:nat->A)bs:RAMPortGraph.names(data f(NetBits.stream bs))=[]. Proof. induction bs;cbn [NetBits.stream data datum RAMPortGraph.names flat_map] in *;now rewrite ?app_nil_r. Qed.
Lemma code_names {A:Set}(f:nat->A)p:RAMPortGraph.names(code f p)=[].
Proof. induction p as [g|p L q R|p L q R];cbn [code NetCircuitSymbols.program RAMPortGraph.names flat_map] in *;try(now rewrite L,R);destruct g;cbn [flat_map RAMPortGraph.names];try reflexivity;rewrite ?app_nil_r;apply literal_names. Qed.
Lemma box_free {A:Set}(f:nat->A)sh t o(w:A->nat):weight w(free_names(box Native f t(node(Receive sh)[o])))=packet w(src f)(NetNativeRules.roots t)+weight w(RAMPortGraph.names o).
Proof. unfold box,body;cbn [free_names RAMPortGraph.names List.app];rewrite projected,boundary;cbn [weight count_at];rewrite !amount_app,wire_interface;
 change(fun j=>@var NetPortSymbols.symbol _ (Some(f j)))with(fun j=>raise(src f j));rewrite lift_packet,wires_raised,raised_weight;cbn [RAMPortGraph.names flat_map weight count_at List.app];rewrite app_nil_r;lia. Qed.
Lemma native_free {A:Set}(f:nat->A)sh t o(w:A->nat):weight w(free_names(native f sh t o))=packet w(src f)(NetNativeRules.roots t)+weight w(RAMPortGraph.names o).
Proof. destruct t;try apply box_free;cbn [native free_names RAMPortGraph.names flat_map NetNativeRules.roots];rewrite !app_nil_r,amount_app;f_equal;unfold packet;f_equal;induction xs;cbn [map flat_map];rewrite ?IHxs,?data_names;reflexivity. Qed.
Lemma boundaries {A:Set}(w:A->nat)(f:nat->A)m o:weight w(free_names(machine f m o))=packet w(src f)(payload m)+weight w(RAMPortGraph.names o).
Proof. revert A w f o;induction m;intros A w f o;cbn [machine payload NetCircuitPortTable.value NetCircuitPortTable.launch free_names RAMPortGraph.names flat_map List.app];rewrite ?native_free,?IHm,?packet_app,?amount_app,?code_names,?data_names,?app_nil_r;try reflexivity.
 all:try(unfold packet;cbn [flat_map List.app];rewrite ?app_nil_r,?amount_app,?code_names,?data_names,?app_nil_r;cbn [weight];lia).
 - cbn [RAMPortGraph.names flat_map];rewrite code_names,app_nil_r;reflexivity.
 - rewrite projected,amount_app,IHm1,IHm2,src_up,!lift_packet;cbn [RAMPortGraph.names flat_map List.app];rewrite app_nil_r,wires_raised;cbn [weight count_at];rewrite raised_weight;lia.
 - unfold packet;cbn [RAMPortGraph.names flat_map];rewrite data_names,app_nil_r,!amount_app;lia. Qed.
Lemma current_output {A:Set}(f:nat->A)m:occurrences(free_names(machine(fun i=>Some(f i))m(var None)))=1.
Proof. rewrite <-weight_occ,boundaries,src_up,no_bound_packet;reflexivity. Qed.
