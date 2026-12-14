From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetInput NetControl NetCircuit PRAMCircuitRules PRAMProgram PRAMState
 PRAMSourceTape PRAMPatternRules PRAMCodePattern PRAMCodeCost PRAMCodeTag PRAMPortData RAMPortGraph PRAMActivePair.
Import ListNotations.
Set Universe Polymorphism.
Definition once {A:Set} x y:=@PRAMActivePair.pair PRAMCodeTag.symbol PRAMCodeTag.positive PRAMCodeTag.table A x y.
Inductive trace {A:Set}:graph PRAMCodeTag.symbol A->nat->graph PRAMCodeTag.symbol A->Prop:=
 |stay g:trace g 0 g|fire g v n o:once g v->trace v n o->trace g(S n)o.
Lemma link {A:Set}(g:graph PRAMCodeTag.symbol A) v i:trace g i v->forall w j,trace v j w->trace g(i+j)w.
Proof. induction 1;intros;cbn;eauto using trace. Qed.
Lemma hit {A:Set}(a b:RAMPortGraph.term PRAMCodeTag.symbol A) t:encounter PRAMCodeTag.positive PRAMCodeTag.table a b=Some t->once(equation a b)t.
Proof. apply PRAMActivePair.couple. Qed.
Definition look {A:Set}(x o:RAMPortGraph.term PRAMCodeTag.symbol A):=equation x(node Read[o]).
Definition reading {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)n i args o:=equation(raw f(port_node n))(node(Count i)[args;o]).
Lemma less i:i<25->(i<?25)=true. Proof. apply Nat.ltb_lt. Qed.
Lemma ticks {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)n:forall i args o,i+n<25->
 trace(reading f n i args o)(S n)(equation args(node(Fields(i+n))[o])).
Proof. induction n as [|n IH];intros i args o D.
 - rewrite Nat.add_0_r;apply fire with(v:=equation args(node(Fields i)[o]));[unfold reading,raw;cbn [port_node datum];apply hit;cbn [encounter PRAMCodeTag.positive];unfold PRAMCodeTag.table;cbn [within andb];rewrite(less i ltac:(lia));reflexivity|constructor].
 - replace(i+S n)with(S i+n)by lia;eapply fire with(v:=reading f n(S i)args o).
   + unfold reading,raw;cbn [port_node datum];apply hit;cbn [encounter PRAMCodeTag.positive];unfold PRAMCodeTag.table;cbn [within andb];rewrite(less i ltac:(lia));cbn [body];
     replace (i<?24)with true by(symmetry;apply Nat.ltb_lt;lia);reflexivity.
   + apply IH;lia.
Qed.
Definition arg g:=chain(match g with BroadcastWord bs|Literal bs=>[stream bs]|_=>[]end).
Definition literal_cost g:=match g with BroadcastWord _|Literal _=>2|_=>1 end.
Lemma number_small g:gate_id g<25.
Proof. destruct g;try destruct f;try destruct op;vm_compute;lia. Qed.
Lemma preparing {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)g o:
 trace(look(raw f(encode(Op g)))o)2(reading f(gate_id g)0(raw f(arg g))o).
Proof. eapply fire;[apply hit;reflexivity|];eapply fire;[apply hit;reflexivity|];constructor. Qed.
Lemma arguments {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)g o:
 trace(equation(raw f(arg g))(node(Fields(gate_id g))[o]))(literal_cost g)
 (equation(node Tagged[PRAMCodeTag.program f(Op g)])o).
Proof. destruct g;try destruct f0;try destruct op.
 all: repeat first [apply stay|eapply fire;[apply hit;reflexivity|]].
Qed.
Fixpoint cost p:=match p with Op g=>2+S(gate_id g)+literal_cost g|Seq a b|Par a b=>3+cost a+cost b end.
Lemma primitive {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)g o:
 trace(look(raw f(encode(Op g)))o)(cost(Op g))(equation(node Tagged[PRAMCodeTag.program f(Op g)])o).
Proof. cbn [cost];eapply link;[eapply link;[apply preparing|apply ticks,number_small]|apply arguments]. Qed.
Definition composite(b:bool):=if b then Seq else Par.
Lemma composite_trace {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)(b:bool) p q o:
 (forall k,trace(look(raw f(encode p))k)(cost p)(equation(node Tagged[PRAMCodeTag.program f p])k))->
 (forall k,trace(look(raw f(encode q))k)(cost q)(equation(node Tagged[PRAMCodeTag.program f q])k))->
 trace(look(raw f(encode(composite b p q)))o)(3+cost p+cost q)(equation(node Tagged[PRAMCodeTag.program f(composite b p q)])o).
Proof. intros L R;replace(3+cost p+cost q)with(S(cost p+S(cost q+1)))by lia.
 eapply fire with(v:=look(raw f(encode p))(node(First b)[raw f(encode q);o]));[destruct b;apply hit;reflexivity|].
 eapply link;[apply L|];eapply fire with(v:=look(raw f(encode q))(node(Second b)[PRAMCodeTag.program f p;o]));[apply hit;reflexivity|].
 eapply link;[apply R|];eapply fire;[apply hit;reflexivity|destruct b;constructor].
Qed.
Theorem translate {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)p:forall o,
 trace(look(raw f(encode p))o)(cost p)(equation(node Tagged[PRAMCodeTag.program f p])o).
Proof. induction p;intros;[apply primitive|apply(composite_trace f true);eassumption|apply(composite_trace f false);eassumption]. Qed.
Lemma within_size p:cost p<=30*NetWords.agents(encode p).
Proof. induction p as [g|p L q R|p L q R];[|cbn [cost encode NetWords.agents];lia|cbn [cost encode NetWords.agents];lia].
 cbn [cost];pose proof(number_small g)as N;assert(G:literal_cost g<=2)by(destruct g;cbn;lia).
 change(2+S(gate_id g)+literal_cost g<=30*S(NetWords.agents(packed(gate_id g)(match g with BroadcastWord bs|Literal bs=>[stream bs]|_=>[]end))));lia. Qed.
Theorem from_compiler {A:Set}(f:nat->RAMPortGraph.term PRAMCodeTag.symbol A)p o:
 trace(equation(node Ready[raw f(encode p)])(node Start[o]))(S(cost p))(equation(node Tagged[PRAMCodeTag.program f p])o).
Proof. eapply fire;[apply hit;reflexivity|apply translate]. Qed.
Theorem full_cost ports extra cs h w:Forall(fun c=>destination c<ports)cs->
 S(cost(NetInput.application ports h extra w cs 334))<=1+30*(ports+extra+NetWords.agents(commands cs)+10+allowance ports extra cs*growth).
Proof. intro F;pose proof(syntax_size ports extra cs h w F);pose proof(within_size(NetInput.application ports h extra w cs 334));lia. Qed.
Lemma physical {A:Set}(g h:graph PRAMCodeTag.symbol A)n:trace g n h->
 PRAMActivePair.path PRAMCodeTag.positive PRAMCodeTag.table g n h.
Proof. induction 1;[constructor|eapply PRAMActivePair.step;eassumption]. Qed.
