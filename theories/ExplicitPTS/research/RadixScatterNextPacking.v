From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixOccurrenceGroups RadixScatterNextInputs.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive kind:Set:=Packet|IntervalProgram|ParentProgram.
Inductive control:Set:=Take(k:kind)|Height(k:kind)|Left(k:kind)|Right(k:kind)(left:bool)|Done(full:bool)|Branch(k:kind).
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:control).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd(Done _)|Cmd(Branch _)=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd(Take _)|Cmd(Branch _)=>2|Cmd(Height _)=>3|Cmd(Left _)=>1|Cmd(Right _ b)=>if b then 2 else 1|Cmd(Done b)=>if b then 3 else 2 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} (t:term symbol A):=node(Sort(RadixPorts.Digit true))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(Sort RadixPorts.Branch)[head;tail].
Definition branched {A:Set} k(x y:term symbol A):=match k with Packet=>cell x y|_=>bus(Branch k)[x;y]end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.EndKey,Cmd(Take _)=>Some(equation(bus(Done false)[v 0;z])(v 1))
 |Sort RadixPorts.Branch,Cmd(Take k)=>Some(equation(v 2)(bus(Height k)[v 0;v 1;v 3]))
 |Sort RadixPorts.EndKey,Cmd(Height _)=>Some(equation(bus(Done true)[z;v 1;v 0])(v 2))
 |Sort(RadixPorts.Digit true),Cmd(Height k)=>Some(equation(cell(v 1)(v 2))(bus(Take k)[v 0;bus(Left k)[v 3]]))
 |Cmd(Done false),Cmd(Left k)=>Some(equation(v 1)(bus(Take k)[v 0;bus(Right k false)[v 2]]))
 |Cmd(Done true),Cmd(Left k)=>Some(equation(v 1)(bus(Take k)[v 0;bus(Right k true)[v 2;v 3]]))
 |Cmd(Done false),Cmd(Right _ false)=>Some(equation(bus(Done false)[bit(v 0);v 1])(v 2))
 |Cmd(Done false),Cmd(Right _ true)=>Some(equation(bus(Done true)[bit(v 0);v 1;v 2])(v 3))
 |Cmd(Done true),Cmd(Right _ false)=>Some(equation(bus(Done true)[bit(v 0);v 1;v 2])(v 3))
 |Cmd(Done true),Cmd(Right k true)=>Some(equation(bus(Done true)[bit(v 0);v 1;branched k(v 3)(v 2)])(v 4))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?5)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b|k:kind|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 5.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Lemma pack_take {X}h:forall(xs:list X),pack_rows h(firstn(2^h)xs)=pack_rows h xs.
Proof. induction h;intro xs;[destruct xs;reflexivity|]. rewrite !pack_split,firstn_firstn,Nat.min_l by(rewrite Nat.pow_succ_r';lia).
 rewrite skipn_firstn_comm;replace(2^S h-2^h)with(2^h)by(rewrite Nat.pow_succ_r';lia);rewrite !IHh;reflexivity. Qed.
Fixpoint fuel {A:Set} h:term symbol A:=match h with 0=>z|S p=>bit(fuel p)end.
Fixpoint listing {A:Set} (xs:list(term symbol A)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Fixpoint tree {A:Set} k(t:rope(term symbol A)):=match t with Leaf x=>x|Fork l r=>branched k(tree k l)(tree k r)end.
Definition saved {A:Set} k(t:option(rope(term symbol A)))(o:term symbol A):=bus(Right k(RadixPorts.has t))(RadixPorts.fields(option_map(tree k)t)++[o]).
Definition start {A:Set} k h xs(o:term symbol A):=equation(listing xs)(bus(Take k)[fuel h;o]).
Definition stop {A:Set} k h tail t(o:term symbol A):=equation(bus(Done(RadixPorts.has t))(fuel h::listing tail::RadixPorts.fields(option_map(tree k)t)))o.
Fixpoint cost {X}h(xs:list X):=match xs with []=>1|_=>match h with 0=>2|S j=>4+cost j xs+cost j(skipn(2^j)xs)end end.
Lemma no_cost {X} h:cost h(@nil X)=1.
Proof. destruct h;reflexivity. Qed.
Theorem pack {A:Set} h:forall k xs(o:term symbol A),
 RadixScatterNextLinearTrace.line positive table(start k h xs o)(cost h xs)(stop k h(skipn(2^h)xs)(pack_rows h xs)o).
Proof. induction h as[|h IH];intros k xs o;destruct xs as[|x xs].
 - apply RadixScatterNextLinearTrace.once;reflexivity.
 - do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - rewrite skipn_nil,pack_empty,no_cost;apply RadixScatterNextLinearTrace.once;reflexivity.
 - set(ys:=x::xs);set(left:=pack_rows h ys);set(tail:=skipn(2^h)ys);set(right:=pack_rows h tail).
   pose proof(IH k ys(bus(Left k)[o]))as L;pose proof(IH k tail(saved k left o))as R.
   change(RadixScatterNextLinearTrace.line positive table(start k(S h)ys o)(4+cost h ys+cost h tail)(stop k(S h)(skipn(2^S h)ys)(pack_rows(S h)ys)o)).
   replace(4+cost h ys+cost h tail)with(S(S(cost h ys+S(cost h tail+1))))by lia.
   rewrite pack_split,pack_take;fold ys left tail right.
   replace(skipn(2^S h)ys)with(skipn(2^h)tail)by(unfold tail;rewrite skipn_skipn,Nat.pow_succ_r';f_equal;lia).
   do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   eapply RadixScatterNextLinearTrace.join;[exact L|].
   eapply RadixScatterNextLinearTrace.fire with(g:=start k h tail(saved k left o));[fold left tail;destruct left;reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact R|];apply RadixScatterNextLinearTrace.once;fold right;destruct left,right,k;reflexivity.
Qed.
Lemma cost_bound {X} h:forall(xs:list X),cost h xs+4<=6*Nat.min(2^h)(length xs)+(if 2^h<=?length xs then 0 else 5*(h+1)).
Proof.
 induction h as[|h IH];intros[|x xs].
 - reflexivity.
 - reflexivity.
 - rewrite no_cost. change (5<=6*Nat.min(2^S h)0+(if 2^S h<=?0 then 0 else 5*(S h+1))).
   assert(B:0<2^S h)by(pose proof(Nat.pow_nonzero 2(S h)ltac:(lia));lia).
   rewrite Nat.min_0_r,(proj2(Nat.leb_gt _ _)B);lia.
 - set(ys:=x::xs);set(a:=2^h);set(tail:=skipn a ys).
   change (4+cost h ys+cost h tail+4<=6*Nat.min(2^S h)(length ys)+(if 2^S h<=?length ys then 0 else 5*(S h+1))).
   rewrite Nat.pow_succ_r';fold a. pose proof(IH ys)as L;pose proof(IH tail)as R;fold a in L,R.
   assert(T:length tail=length ys-a)by(apply length_skipn).
   destruct(Nat.leb_spec a(length ys)),(Nat.leb_spec a(length tail)),(Nat.leb_spec(2*a)(length ys));try lia;
     rewrite ?Nat.min_l,?Nat.min_r in * by lia;try lia.
   assert(E:tail=[])by(apply length_zero_iff_nil;lia);rewrite E,no_cost;lia.
Qed.
Corollary bounded {X}h(xs:list X):cost h xs<=6*length xs+5*(h+1).
Proof. pose proof(cost_bound h xs);destruct(2^h<=?length xs);lia. Qed.
Print Assumptions signature.
Print Assumptions pack.
Print Assumptions bounded.
