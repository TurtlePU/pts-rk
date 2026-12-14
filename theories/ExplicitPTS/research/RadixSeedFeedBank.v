From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixSeedFeed.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPieceBank RadixScatterNextPackBanks RadixScatterNextInputs RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition leaf {X:Set}bs:term P.symbol X:=node(P.Sort RadixPorts.Single)[P.z;rename P.Sort(RadixPorts.bits bs)].
Fixpoint shape {X:Set}(t:rope(list bool)):term symbol X:=match t with Leaf bs=>pair z(word bs)|Fork a b=>cons_(shape a)(shape b)end.
Definition bank {X:Set}t:term symbol X:=match t with None=>z|Some a=>shape a end.
Definition entry {X:Set} f rw xs(o:term symbol X):=equation(words xs)(c Begin[gauge f;gauge rw;o]).
Definition seed {X:Set} f rw t(o:term symbol X):=equation(bank t)(node Boot[word(repeat false rw);word(repeat false f);o]).
Definition bound f rw xs:=rwcost rw xs + 6*length xs+5*(f+1)+4*f+2*rw+13.
Lemma pack_hit p n g:P.table p n=Some g->table(Pack p)(Pack n)=Some(place Pack g).
Proof. change(P.table p n=Some g->option_map(place Pack)(P.table p n)=Some(place Pack g));intros ->;reflexivity. Qed.
Definition image_ {X:Set}(o:term symbol X)(t:term P.symbol unit):=sub_term(fun _=>o)(rename Pack t).
Lemma im_node {X:Set}(o:term symbol X)s ts:image_ o(node s ts)=node(Pack s)(map(image_ o)ts).
Proof. unfold image_;cbn [rename sub_term];rewrite map_map;reflexivity. Qed.
Lemma im_bit {X:Set}(o:term symbol X)bs:image_ o(rename P.Sort(RadixPorts.bits bs))=word bs.
Proof. induction bs;[reflexivity|change(bit a(image_ o(rename P.Sort(RadixPorts.bits bs)))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma im_leaf {X:Set}(o:term symbol X)bs:image_ o(leaf bs)=pair z(word bs).
Proof. unfold leaf;rewrite im_node;cbn [map];rewrite im_bit;reflexivity. Qed.
Lemma im_list {X:Set}(o:term symbol X)xs:image_ o(P.listing(map leaf xs))=listing xs.
Proof. induction xs;[reflexivity|change(cons_(image_ o(leaf a))(image_ o(P.listing(map leaf xs)))=cons_(pair z(word a))(listing xs));now rewrite im_leaf,IHxs]. Qed.
Lemma im_tree {X:Set}(o:term symbol X)t:image_ o(P.tree P.Packet(rmap leaf t))=shape t.
Proof. induction t;[apply im_leaf|change(cons_(image_ o(P.tree P.Packet(rmap leaf t1)))(image_ o(P.tree P.Packet(rmap leaf t2)))=cons_(shape t1)(shape t2));now rewrite IHt1,IHt2]. Qed.
Lemma im_fuel {X:Set}(o:term symbol X)h:image_ o(P.fuel h)=word(repeat true h).
Proof. induction h;[reflexivity|change(bit true(image_ o(P.fuel h))=bit true(word(repeat true h)));now rewrite IHh]. Qed.
Definition packed {X:Set} f t(o:term symbol X):=match t with Some a=>equation(pk(P.Done true)[word(repeat true f);z;shape a])o
 |None=>equation(pk(P.Done false)[word(repeat true f);z])o end.
Local Abbreviation run:=(U.line positive table).
Lemma pack_rows_run {X:Set} f xs(o:term symbol X):length xs<=2^f->
 run(equation(listing xs)(pk(P.Take P.Packet)[word(repeat true f);o]))(P.cost f xs)(packed f(pack_rows f xs)o).
Proof. intro Fit;pose proof(@P.pack unit f P.Packet(map leaf xs)(var tt))as R.
 pose proof(@U.install _ _ _ _ Pack P.positive positive P.table table(fun _=>eq_refl)pack_hit(fun _:unit=>o)_ _ _ R)as H.
 rewrite RadixScatterNextPackBanks.map_cost,skipn_all2 in H by(now rewrite length_map). rewrite RadixScatterNextPieceBank.pack_map in H by assumption.
 unfold P.start,P.stop in H;destruct(pack_rows f xs)as[t|]eqn:T;unfold graft in H;cbn [option_map P.bus place sub_graph]in H.
 - change(run(equation(image_ o(P.listing(map leaf xs)))(pk(P.Take P.Packet)[image_ o(P.fuel f);o]))(P.cost f xs)
  (equation(pk(P.Done true)[image_ o(P.fuel f);z;image_ o(P.tree P.Packet(rmap leaf t))])o))in H;now rewrite im_list,!im_fuel,im_tree in H.
 - change(run(equation(image_ o(P.listing(map leaf xs)))(pk(P.Take P.Packet)[image_ o(P.fuel f);o]))(P.cost f xs)
  (equation(pk(P.Done false)[image_ o(P.fuel f);z])o))in H;now rewrite im_list,!im_fuel in H. Qed.
Lemma finish {X:Set} f rw t(o:term symbol X):run(packed f t(c Packed[word(repeat false rw);o]))(1+(1+((2*f+1)+1)))(seed f rw t o).
Proof. destruct t as[t|];eapply U.fire;[reflexivity|eapply U.fire;[reflexivity|eapply U.join;[apply recast|apply U.once;reflexivity]]|reflexivity|eapply U.fire;[reflexivity|eapply U.join;[apply recast|apply U.once;reflexivity]]]. Qed.
Theorem prepare {X:Set}f rw xs(o:term symbol X):length xs<=2^f->
 exists d,run(entry f rw xs o)d(seed f rw(pack_rows f(map(resized rw)xs))o) /\ d<=bound f rw xs.
Proof. intro Fit;set(ys:=map(resized rw)xs);destruct(scan_words rw xs(c Plan[gauge f;o]))as[d[R D]];fold ys in R.
 set(cost:=P.cost f ys);set(back:=1+(1+((2*f+1)+1))).
 exists(1+(d+(1+((2*rw+1)+(1+((2*f+1)+(1+(cost+back))))))));split.
 - eapply U.fire with(g:=equation(words xs)(c Scan[gauge rw;c Plan[gauge f;o]]));[destruct xs;reflexivity|].
   eapply U.join;[exact R|];eapply U.fire;[reflexivity|];eapply U.join;[apply cast_|].
   eapply U.fire;[reflexivity|];eapply U.join;[apply cast_|];eapply U.fire;[reflexivity|].
   eapply U.join;[apply pack_rows_run;unfold ys;now rewrite length_map|apply finish].
 - assert(Bound:cost<=6*length xs+5*(f+1))by(unfold cost;eapply Nat.le_trans;[apply P.bounded|unfold ys;rewrite length_map;reflexivity]);unfold bound,back;clear -Bound D;lia. Qed.
Lemma pack_deeper {A} h:forall k(xs:list A),length xs<=2^h->pack_rows(h+k)xs=pack_rows h xs.
Proof. induction k;intros xs H;[now rewrite Nat.add_0_r|];rewrite Nat.add_succ_r,RadixScatterNextInputs.pack_split.
 assert(C:length xs<=2^(h+k))by(eapply Nat.le_trans;[exact H|apply Nat.pow_le_mono_r;lia]).
 rewrite (firstn_all2 _ C),(skipn_all2 _ C),RadixScatterNextInputs.pack_empty,IHk by assumption.
 destruct(pack_rows h xs);reflexivity. Qed.
Print Assumptions prepare.
Print Assumptions pack_deeper.
