From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups.
From PTSrk.ExplicitPTS.research Require RadixScatterNextShared RadixScatterNextTemplates RadixScatterNextLinearTrace RadixPorts RadixRankPorts RadixAdjacentPorts RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module T:=RadixScatterNextTemplates. Module S:=RadixScatterNextShared. Module P:=S.P. Module R:=S.R.
Inductive cmd:Set:=Start|Append|Save|Appended|For1|Stage2|Clean1|Stage3|Clean2|Stage4|Clean3|Packed|Store.
Inductive symbol:Set:=Old(s:T.symbol)|Ctl(c:cmd).
Definition shared s:=Old(T.Old s).
Definition pack s:=shared(S.pack s).
Definition render s:=shared(S.render s).
Definition sort s:=shared(S.sort s).
Definition positive s:=match s with Old a=>T.positive a|Ctl Appended|Ctl Packed=>true|_=>false end.
Definition arity s:=match s with Old a=>T.arity a|Ctl Start=>3|Ctl Append|Ctl Save|Ctl For1=>2|Ctl Appended=>1|Ctl Stage2|Ctl Stage3|Ctl Stage4=>5
 |Ctl Clean1|Ctl Clean2|Ctl Clean3|Ctl Store=>7|Ctl Packed=>6 end.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Ctl c)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set}(x:term symbol A):=node(sort(RadixPorts.Digit true))[x].
Definition cell {A:Set}(x y:term symbol A):=node(sort RadixPorts.Branch)[x;y].
Definition pc {A:Set} c(ws:list(term symbol A)):=node(pack(P.Cmd c))ws.
Inductive kind:Set:=Banks|Cons|Nil|Joined|Done.
Definition decode (x:symbol):option kind:=match x with
 |Old(T.Old(S.Render(R.Cmd R.Banks)))=>Some Banks
 |Old(T.Old(S.Core(S.K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R(RadixRankPorts.Branch false false false))))))=>Some Cons
 |Old(T.Old(S.Core(S.K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R RadixRankPorts.End)))))=>Some Nil
 |Ctl Appended=>Some Joined|Old(T.Old(S.Pack(P.Cmd(P.Done true))))=>Some Done|_=>None end.
Definition v:=@var symbol nat.
Definition extra k c:option(graph symbol nat):=match k,c with
 |Banks,Start=>Some(equation(v 0)(bus Append[v 2;bus For1[v 6;bus Stage2[v 1;v 3;v 4;v 5;bus Store[v 7;v 8;v 9;v 10;v 11;v 12;v 13]]]]))
 |Cons,Append=>Some(equation(v 1)(bus Append[v 2;bus Save[v 0;v 3]]))
 |Nil,Append=>Some(equation(bus Appended[v 0])(v 1))
 |Joined,Save=>Some(equation(bus Appended[cell(v 1)(v 0)])(v 2))
 |Joined,For1=>Some(equation(v 0)(pc(P.Take P.Packet)[v 1;v 2]))
 |Done,Stage2|Done,Stage3|Done,Stage4=>Some(equation(v 1)(bus(match c with Stage2=>Clean1|Stage3=>Clean2|_=>Clean3 end)[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 (* Clean1(ff,packet,slots,dirs,hA,hB,post). *)
 |Nil,Clean1=>Some(equation(v 2)(pc(P.Take P.ParentProgram)[v 4;bus Stage3[v 3;v 5;v 1;v 0;v 6]]))
 (* Clean2(hA,parent,dirs,hB,packet,ff,post). *)
 |Nil,Clean2=>Some(equation(v 2)(pc(P.Take P.IntervalProgram)[bit(v 3);bus Stage4[v 4;v 1;v 5;v 0;v 6]]))
 (* Clean3(succ(hB),dir,packet,parent,ff,hA,post). *)
 |Nil,Clean3=>Some(equation(bus Packed[v 2;v 3;v 1;v 4;v 5;v 0])(v 6))
 |_,_=>None end.
Definition table x y:=match y with Old b=>match x with Old a=>option_map(place Old)(T.table a b)|_=>None end
 |Ctl c=>match decode x with Some k=>extra k c|None=>None end end.
Definition tag k:=match k with Banks=>render(R.Cmd R.Banks)|Cons=>sort RadixPorts.Branch|Nil=>sort RadixPorts.EndKey|Joined=>Ctl Appended|Done=>pack(P.Cmd(P.Done true))end.
Lemma decoded x k:decode x=Some k->x=tag k.
Proof. destruct x as[x|c];[destruct x as[x|c];try discriminate;destruct x as[k'| | |r|p];try discriminate;[destruct k' as[lv| | | |];try discriminate;destruct lv as[a| | | | | | | |];try discriminate;destruct a;try discriminate;destruct s;try discriminate;repeat match goal with b:bool|-_=>destruct b end|destruct r as[r|r];try discriminate;destruct r|destruct p as[p|p];try discriminate;destruct p;try destruct full]|destruct c];try discriminate;intro E;inversion E;reflexivity. Qed.
Definition checked k c:=match extra k c with None=>true|Some g=>positive(tag k) && negb(positive(Ctl c)) && conserved(free_names g)(seq 0(arity(tag k)+arity(Ctl c))) && bound_ok g && graph_arity arity g && (size g<=?16)end.
Lemma extra_rules k c:checked k c=true.
Proof. destruct k,c;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 16.
Proof. intros x y g T0;destruct y as[b|c];[destruct x as[a|c];try discriminate|].
 - assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old T.positive positive T.arity arity T.table 16 a b g (fun _=>eq_refl)(fun _=>eq_refl)T.signature);exact T0).
   change(option_map(place Old)(T.table a b)=Some g)in T0;destruct(T.table a b)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in H;rewrite regraph_size;destruct(@T.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(match decode x with Some b=>extra b c|None=>None end=Some g)in T0;destruct(decode x)as[k|]eqn:X;try discriminate;apply decoded in X;subst;pose proof(extra_rules k c)as H;unfold checked in H;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as [[[[[Pol N] F] B] Ar] L];repeat split;auto using conservation,internal_ok. Qed.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPieceBank.
Lemma sh_hit p n g:S.table p n=Some g->table(shared p)(shared n)=Some(place shared g).
Proof. intro X;change(option_map(place Old)(option_map(place T.Old)(S.table p n))=Some(place shared g));rewrite X;cbn [option_map];now rewrite place_twice. Qed.
Lemma pk_hit p n g:P.table p n=Some g->table(pack p)(pack n)=Some(place pack g).
Proof. intro X;pose proof(sh_hit _ _ (S.pack_hit _ _ X))as F;rewrite place_twice in F;exact F. Qed.
Local Abbreviation run:=(RadixScatterNextLinearTrace.line positive table).
Fixpoint fuel {A:Set} h:term symbol A:=match h with 0=>z|S t=>bit(fuel t)end.
Fixpoint listing {A:Set}(xs:list(term symbol A)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Fixpoint tree {A:Set} k(t:rope(term symbol A)):=match t with Leaf x=>x|Fork l r=>match k with P.Packet=>cell(tree k l)(tree k r)|_=>pc(P.Branch k)[tree k l;tree k r] end end.
Definition embedded {A:Set}(t:term P.symbol(term symbol A)):=sub_term(fun x=>x)(rename pack t).
Lemma tree_graft {A:Set} k(t:rope(term symbol A)):embedded(P.tree k(rmap (@var P.symbol _) t))=tree k t.
Proof. induction t as[x|l L r R];[reflexivity|]. destruct k.
 - change(cell(embedded(P.tree P.Packet(rmap (@var P.symbol _)l)))(embedded(P.tree P.Packet(rmap (@var P.symbol _)r)))=cell(tree P.Packet l)(tree P.Packet r));now rewrite L,R.
 - change(pc(P.Branch P.IntervalProgram)[embedded(P.tree P.IntervalProgram(rmap (@var P.symbol _)l));embedded(P.tree P.IntervalProgram(rmap (@var P.symbol _)r))]=pc(P.Branch P.IntervalProgram)[tree P.IntervalProgram l;tree P.IntervalProgram r]);now rewrite L,R.
 - change(pc(P.Branch P.ParentProgram)[embedded(P.tree P.ParentProgram(rmap (@var P.symbol _)l));embedded(P.tree P.ParentProgram(rmap (@var P.symbol _)r))]=pc(P.Branch P.ParentProgram)[tree P.ParentProgram l;tree P.ParentProgram r]);now rewrite L,R. Qed.
Lemma fuel_graft {A:Set} h:embedded(@P.fuel (term symbol A) h)=fuel h.
Proof. induction h;[reflexivity|change(bit(embedded(@P.fuel (term symbol A) h))=bit(fuel h));now rewrite IHh]. Qed.
Lemma list_graft {A:Set} (xs:list(term symbol A)):embedded(P.listing(map (@var P.symbol _)xs))=listing xs.
Proof. induction xs;[reflexivity|change(cell a(embedded(P.listing(map (@var P.symbol _)xs)))=cell a(listing xs));now rewrite IHxs]. Qed.
Lemma map_cost {A B} (f:A->B) h:forall xs,P.cost h(map f xs)=P.cost h xs.
Proof. induction h;intros[|x xs];try reflexivity.
 change(4+P.cost h(map f(x::xs))+P.cost h(skipn(2^h)(map f(x::xs)))=4+P.cost h(x::xs)+P.cost h(skipn(2^h)(x::xs))).
 now rewrite skipn_map,!IHh. Qed.
Lemma pack_all {A:Set} k h(xs:list(term symbol A))t(o:term symbol A):
 length xs<=2^h->pack_rows h xs=Some t->run(equation(listing xs)(pc(P.Take k)[fuel h;o]))(P.cost h xs)(equation(pc(P.Done true)[fuel h;z;tree k t])o).
Proof. intros Cap Tree. set(ys:=map (@var P.symbol _)xs);pose proof(@P.pack _ h k ys(var o))as Q.
 pose proof(@RadixScatterNextLinearTrace.install _ _ _ _ pack P.positive positive P.table table S.ppol pk_hit (fun x=>x) _ _ _ Q)as F.
 unfold ys in F;rewrite map_cost,skipn_all2 in F by(now rewrite length_map);rewrite RadixScatterNextPieceBank.pack_map,Tree in F by exact Cap.
 change(run(equation(embedded(P.listing(map (@var P.symbol _)xs)))(pc(P.Take k)[embedded(@P.fuel (term symbol A) h);o]))(P.cost h xs)
 (equation(pc(P.Done true)[embedded(@P.fuel (term symbol A) h);z;embedded(P.tree k(rmap (@var P.symbol _)t))])o))in F.
 now rewrite list_graft,fuel_graft,tree_graft in F. Qed.
Lemma appending {A:Set} xs:forall ys(o:term symbol A),run(equation(listing xs)(bus Append[listing ys;o]))(2*length xs+1)(equation(bus Appended[listing(xs++ys)])o).
Proof. induction xs;intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace(2*S(length xs)+1)with(S((2*length xs+1)+1))by lia;eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply IHxs|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Definition banks {A:Set} f h ds sites qs dirs mask step home cap(o:term symbol A):=equation(node(render(R.Cmd R.Banks))
 [listing ds;listing sites;listing qs;listing dirs;fuel h;fuel h;fuel f;mask;step;home;cap])o.
Definition charge {X}h f(ds qs sites dirs:list X):=2*length ds+P.cost f(ds++qs)+P.cost h sites+P.cost(S h)dirs+9.
Definition after {A:Set} mask step home cap ww rest(o:term symbol A):=bus Store[mask;step;home;cap;ww;rest;o].
Definition result {A:Set} f h a b d (post:term symbol A):=equation(bus Packed[tree P.Packet a;tree P.ParentProgram b;tree P.IntervalProgram d;fuel f;fuel h;fuel(S h)])post.
Theorem pack_banks {A:Set} f h ds slots qs dirs mask step home cap ww rest(o:term symbol A) a b d:
 length(ds++qs)<=2^f->length slots<=2^h->length dirs<=2^S h->
 pack_rows f(ds++qs)=Some a->pack_rows h slots=Some b->pack_rows(S h)dirs=Some d->
 run(banks f h ds slots qs dirs mask step home cap(bus Start[ww;rest;o]))(charge h f ds qs slots dirs)(result f h a b d(after mask step home cap ww rest o)).
Proof. intros C1 C2 C3 Pa Pb Pd. unfold charge.
 replace(2*length ds+P.cost f(ds++qs)+P.cost h slots+P.cost(S h)dirs+9)with
 (S((2*length ds+1)+S(P.cost f(ds++qs)+S(S(P.cost h slots+S(S(P.cost(S h)dirs+2)))))))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[apply appending|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[apply(pack_all _ _ _ _ C1 Pa)|].
 do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]). eapply RadixScatterNextLinearTrace.join;[apply(pack_all _ _ _ _ C2 Pb)|].
 do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]). eapply RadixScatterNextLinearTrace.join;[apply(pack_all _ _ _ _ C3 Pd)|].
 do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor. Qed.
Theorem work_bound {X}h f(ds qs sites dirs:list X):charge h f ds qs sites dirs<=8*length ds+6*(length qs+length sites+length dirs)+5*f+10*h+29.
Proof. unfold charge;pose proof(P.bounded f(ds++qs))as P1;pose proof(P.bounded h sites)as P2;pose proof(P.bounded(S h)dirs)as P3;rewrite length_app in P1;lia. Qed.
Print Assumptions signature.
Print Assumptions pack_banks.
Print Assumptions work_bound.
