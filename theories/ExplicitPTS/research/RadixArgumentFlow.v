From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU Intervals PRAMNames CompactRecords CompactScope RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents RadixArgumentHost.
From PTSrk.ExplicitPTS.research Require RadixArgumentCompile RadixArgumentWidths RadixOperandTokenFlow.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C:=RadixArgumentCompile. Module B:=RadixArgumentWidths. Module L:=RadixArgumentLayout. Module F:=RadixOperandTokenFlow.
Definition syntax s:=Core(F.syntax s).
Definition bytes {U:Set} bs:term label U:=rename Core(F.bytes bs).
Definition tree {U:Set} w i x:term label U:=rename fromO(O.owned w i x).
Definition stack {U:Set} w src xs:term label U:=rename fromA(A.pile w src xs(A.c A.Nil[])).
Definition events {U:Set} es:term label U:=rename Core(F.tape es).
Definition directory {U:Set} w ds:term label U:=rename fromR(R.assoc w ds).
Definition mlabel k:=Core(H.fromM k).
Fixpoint words {U:Set} w ts(tail:term label U):term label U:=match ts with []=>tail|t::rest=>
 node(Core(H.Eval M.Cons))[bytes(digits(S(S w))(token_word t));words w rest tail]end.
Definition start {U:Set} w pt(tail o:term label U):=equation(bytes(digits w 0))(node(Num(O.Tick false))[node(New Start)[rename syntax pt;tail;o]]).
Definition finish {U:Set} w n k ds(tail:term label U):=node(New Finish)[directory w ds;bytes(digits w n);bytes(digits w k);tail].
Lemma raw_bytes {U:Set} bs:rename base(@P.word U bs)=bytes bs.
Proof. unfold bytes;rewrite <-F.raw_word,rename_twice;reflexivity. Qed.
Lemma mbytes {U:Set} bs:rename mlabel(@M.bytes U bs)=bytes bs.
Proof. unfold bytes,F.bytes,mlabel;rewrite rename_twice;reflexivity. Qed.
Lemma obytes {U:Set} bs:rename fromO(@O.bytes U bs)=bytes bs.
Proof. unfold O.bytes;rewrite rename_twice;change(fun z=>fromO(O.Keep z))with base;apply raw_bytes. Qed.
Lemma abytes {U:Set} bs:rename fromA(@A.bytes U bs)=bytes bs.
Proof. unfold A.bytes;rewrite rename_twice;apply obytes. Qed.
Lemma rbytes {U:Set} bs:rename fromR(@R.bytes U bs)=bytes bs.
Proof. unfold R.bytes;rewrite rename_twice;apply abytes. Qed.
Lemma ground {U V:Set}(f:U->term label V)bs:sub_term f(bytes bs)=bytes bs.
Proof. rewrite <-!raw_bytes;apply F.wordE. Qed.
Lemma oterm {U V:Set}(f:U->term label V)w i x:sub_term f(@tree U w i x)=tree w i x.
Proof. revert i;induction x;intro i;unfold tree in *;cbn [O.owned O.row O.ctl rename sub_term map];rewrite !obytes,!ground,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma source {U V:Set}(f:U->term label V)x:sub_term f(rename fromO(O.source x))=rename syntax(drawing x).
Proof. unfold O.source;rewrite rename_twice;change(fun z=>fromO(O.Keep z))with base;rewrite F.treeE.
 unfold base,H.base;rewrite <-(rename_twice I.from(fun z=>Core(H.Core(Q.Old z))));rewrite I.on_syntax,rename_twice;reflexivity. Qed.
Lemma expr_ground {U V:Set}(f:U->term label V)w src e:sub_term f(rename fromA(A.drawing w src e))=rename fromA(A.drawing w src e).
Proof. induction e;[destruct a| |];cbn [A.drawing A.item A.owner A.c rename sub_term map];rewrite ?abytes,?ground,?IHe,?IHe1,?IHe2;reflexivity. Qed.
Lemma stack_ground {U V:Set}(f:U->term label V)w src xs:sub_term f(stack w src xs)=stack w src xs.
Proof. induction xs;unfold stack in *;cbn [A.pile A.push A.c rename sub_term map];rewrite ?expr_ground,?IHxs;reflexivity. Qed.
Lemma dir_ground {U V:Set}(f:U->term label V)w ds:sub_term f(directory w ds)=directory w ds.
Proof. induction ds as [|[p i]ds IH];unfold directory in *;cbn [R.assoc R.c rename sub_term map];rewrite ?rbytes,?ground,?IH;reflexivity. Qed.
Lemma tape_ground {U V:Set}(f:U->term label V)es:sub_term f(events es)=events es.
Proof. induction es as [|[k bs|b]es IH];[reflexivity| |].
 - change(node(Core(H.Eval(M.Row k)))[sub_term f(bytes bs);sub_term f(events es)]=node(Core(H.Eval(M.Row k)))[bytes bs;events es]);now rewrite ground,IH.
 - change(node(Core(H.Eval(M.Shift b)))[sub_term f(events es)]=node(Core(H.Eval(M.Shift b)))[events es]);now rewrite IH.
Qed.
Definition atom_only e:=match e with Atom _ _=>True|Move _=>False end.
Lemma transfer_rows {U V:Set}(f:U->term label V)es:Forall atom_only es->sub_term f(rename fromR(R.rows es))=events es.
Proof. induction 1 as[|[k bs|b]es Ok Tail IH];[reflexivity| |contradiction].
 change(node(Core(H.Eval(M.Row k)))[sub_term f(rename fromR(R.bytes bs));sub_term f(rename fromR(R.rows es))]=node(Core(H.Eval(M.Row k)))[bytes bs;events es]).
 now rewrite rbytes,ground,IH. Qed.
Lemma emit_atoms src e:forall es,Forall atom_only es->Forall atom_only(R.emit src e es).
Proof. induction e;intros es Good;cbn [R.emit];[destruct a;constructor;auto;exact I|apply IHe2,IHe1;constructor;auto;exact I|apply IHe;auto]. Qed.
Lemma text_atoms src rs:forall es,Forall atom_only es->Forall atom_only(R.all_events src rs es).
Proof. induction rs;cbn [R.all_events];intros;auto using emit_atoms. Qed.
Lemma var_width {U V:Set} w x:T.width_ok w(@drawing U x)->T.width_ok w(@drawing V x).
Proof. induction x;cbn [drawing];rewrite !T.width_make;intros [Sz G]. all:split;[exact Sz|].
 all:repeat match goal with F:Forall _ (_::_)|-_=>apply Forall_cons_iff in F as [? ?]end;repeat constructor;auto.
Qed.
Lemma copying {U:Set} bs(o:term label U):W.path pos table(equation(bytes bs)(node(Num(O.Tick false))[o]))(O.timing bs)(O.timing bs)
 (equation(node(Num O.Digits)[bytes bs;bytes bs])o).
Proof. pose proof(@O.tick unit bs false(var tt))as P0;change(Nat.b2n false)with 0 in P0;rewrite Nat.add_0_r,O.canon in P0.
 pose proof(@transfer _ _ _ fromO(fun _:unit=>o)O.pos O.table opol ohit _ _ _ _ P0)as Z.
 unfold graft in Z;cbn [place sub_graph O.ctl rename sub_term map]in Z;rewrite !obytes,!ground in Z;exact Z. Qed.
Lemma numbered {U:Set} w x(o:term label U):O.Bounds.nodes x<=2^w->
 W.path pos table(equation(rename syntax(drawing x))(node(Num O.Assign)[bytes(digits w 0);o]))(O.fee w x)(O.fee w x)
 (equation(node(Num O.Done)[tree w 0 x;bytes(digits w(O.Bounds.nodes x))])o).
Proof. intro Fit;pose proof(@O.number_source unit w x 0(var tt)Fit)as P0;pose proof(@transfer _ _ _ fromO(fun _:unit=>o)O.pos O.table opol ohit _ _ _ _ P0)as Z.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename fromO(O.source x)))(node(Num O.Assign)[sub_term(fun _:unit=>o)(rename fromO(O.bytes(digits w 0)));o]))
 (O.fee w x)(O.fee w x)(equation(node(Num O.Done)[sub_term(fun _:unit=>o)(tree w 0 x);sub_term(fun _:unit=>o)(rename fromO(O.bytes(digits w(O.Bounds.nodes x))))])o))in Z;
 rewrite source,!obytes,!ground,oterm in Z;exact Z. Qed.
Lemma compiled {U:Set} w src x lib(o:term label U):logical x=CompactRecords.library_node lib->T.width_ok src(@drawing U x)->scoped_file lib=true->
 exists d,W.path pos table(equation(node(Shape(A.Fetch A.File))[tree w 0 x;node(Shape A.End)[]])
 (node(Shape A.Resume)[node(Shape A.Nil)[];node(Shape A.Nil)[];o]))d d(equation(node(Shape A.Result)[node(Shape A.Nil)[];stack w src(L.roots lib 0 [])])o) /\ d<=A.budget w src x+1.
Proof. intros Eq Width Fit;destruct(@C.compile unit w src x lib(var tt)Eq(@var_width U unit src x Width)Fit)as[d[P0 Bound]];
 pose proof(@transfer _ _ _ fromA(fun _:unit=>o)A.pos A.table apol ahit _ _ _ _ P0)as Z.
 change(W.path pos table(equation(node(Shape(A.Fetch A.File))[sub_term(fun _:unit=>o)(rename fromA(A.source w 0 x));node(Shape A.End)[]])
 (node(Shape A.Resume)[node(Shape A.Nil)[];node(Shape A.Nil)[];o]))d d(equation(node(Shape A.Result)[node(Shape A.Nil)[];sub_term(fun _:unit=>o)(stack w src(L.roots lib 0 []))])o))in Z.
 unfold A.source in Z;rewrite rename_twice in Z;change(fun x=>fromA(A.Orig x))with fromO in Z;change(rename fromO(O.owned w 0 x))with(@tree unit w 0 x)in Z;
 rewrite oterm,stack_ground in Z;exists d;auto. Qed.
Lemma surveyed {U:Set} w src rs(o:term label U):L.total rs<=2^w->
 let es:=R.all_events src rs [] in let ds:=rev(L.directory rs 0)in
 W.path pos table(equation(stack w src rs)(node(Scan R.Forest)[bytes(digits w 0);node(Core(H.Eval M.EndEvents))[];node(Scan R.EndMap)[];o]))
 (R.total_cost w rs)(R.total_cost w rs)(equation(node(Scan R.Result)[events es;directory w ds;bytes(digits w(L.total rs))])o).
Proof. intro Fit;cbn zeta;pose proof(@R.sweep unit w src rs 0 [] [](var tt) Fit)as P0;rewrite R.directory,app_nil_r in P0.
 pose proof(@transfer _ _ _ fromR(fun _:unit=>o)R.pos R.table rpol rhit _ _ _ _ P0)as Z.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename fromR(R.pile w src rs)))(node(Scan R.Forest)[sub_term(fun _:unit=>o)(rename fromR(R.bytes(digits w 0)));node(Core(H.Eval M.EndEvents))[];node(Scan R.EndMap)[];o]))
 (R.total_cost w rs)(R.total_cost w rs)(equation(node(Scan R.Result)[sub_term(fun _:unit=>o)(rename fromR(R.rows(R.all_events src rs [])));
 sub_term(fun _:unit=>o)(directory w(rev(L.directory rs 0)));sub_term(fun _:unit=>o)(rename fromR(R.bytes(digits w(L.total rs))))])o))in Z.
 unfold R.pile in Z;rewrite rename_twice in Z;change(fun z=>fromR(R.Orig z))with fromA in Z;
 change(rename fromA(A.pile w src rs(A.c A.Nil[])))with(@stack unit w src rs)in Z;
 rewrite stack_ground,dir_ground,!rbytes,!ground,transfer_rows in Z by(apply text_atoms;constructor);exact Z. Qed.
Lemma mhit p n g:M.table p n=Some g->table(mlabel p)(mlabel n)=Some(place mlabel g).
Proof. intro G;pose proof(@core_hit _ _ _ (@H.val_hit _ _ _ G))as Embedded;rewrite place_twice in Embedded;exact Embedded. Qed.
Lemma mout {U V:Set}(f:U->term label V)w ts t:sub_term f(rename mlabel(M.output w ts t))=words w ts(sub_term f(rename mlabel t)).
Proof. induction ts;[reflexivity|cbn [M.output words M.c rename sub_term map];rewrite mbytes,ground,IHts;reflexivity]. Qed.
Lemma evaluated {U:Set} w src rs(tail o:term label U):src<=w->Forall(B.valid src)rs->
 let es:=R.all_events src rs [] in W.path pos table(equation(events es)(node(Core(H.Eval M.Run))[bytes(digits w 0);tail;o]))(M.cost w es)(M.cost w es)
 (equation(words w(L.text rs)tail)o).
Proof. intros SW Good es;assert(0<2^w)by(assert(2^w<>0)by(apply Nat.pow_nonzero;lia);lia);set(z:=digits w 0);assert(Z0:number z=0)by(unfold z;apply digits_number;lia).
 pose proof(@M.evaluate bool es w z [](var false)(var true)(digits_length _ _))as P0;rewrite Z0 in P0;
 specialize(P0 ltac:(lia)ltac:(unfold es;apply B.forest_safe;[exact SW|exact I])).
 unfold es in P0;rewrite(@B.text src rs Good),app_nil_r in P0;cbn [read_rev snd]in P0;fold es in P0.
 set(f:=fun b:bool=>if b then o else tail);pose proof(@transfer _ _ _ mlabel f M.pos M.table H.mpolar mhit _ _ _ _ P0)as Trace.
 change(W.path pos table(equation(sub_term f(rename mlabel(M.tape es)))(node(Core(H.Eval M.Run))[sub_term f(rename mlabel(M.bytes z));tail;o]))(M.cost w es)(M.cost w es)
 (equation(sub_term f(rename mlabel(M.output w(L.text rs)(var false))))o))in Trace.
 unfold events,F.tape;rewrite rename_twice;change(fun s=>Core(H.fromM s))with mlabel;rewrite mbytes,ground,mout in Trace.
 assert(G:sub_term f(rename mlabel(M.tape es))=rename mlabel(M.tape es)).
 { pose proof(@tape_ground bool U f es)as E;unfold events,F.tape in E;rewrite !rename_twice in E;exact E. }
 rewrite G in Trace;exact Trace. Qed.
Lemma complete_arithmetic w src n k a s e: k<=(w+src+10)*n+1->a+1=(2*w+4)*n->
 s<=1+(2*w+7)*(3*n)->e<=(3*w+4)*(2*n)+(w+2)->
 (2*w+1)+(1+(a+(1+((2*w+1)+(1+(k+(1+(1+(s+(1+e))))))))))
 <=(15*w+src+43)*n+5*w+14.
Proof. intros;nia. Qed.
Theorem shared_arguments {U:Set} w src (pt:term T.label U) lib(tail o:term label U):
 T.represents pt(CompactRecords.library_node lib)->T.width_ok src pt->scoped_file lib=true->src<=w->2*L.lib_size lib<=2^w->
 let rs:=L.roots lib 0 [] in let ds:=rev(L.directory rs 0)in let n:=L.lib_size lib in let k:=L.total rs in
 exists d,W.path pos table(start w pt tail o)d d(equation(words w(L.text rs)tail)(finish w n k ds o)) /\ d<=(15*w+src+43)*n+5*w+14.
Proof.
 intros Rep Width Scoped SW Space rs ds n k;destruct(complete Rep)as [x[-> Eq]];set(z:=digits w 0).
 assert(Ns:O.Bounds.nodes x=n)by(unfold O.Bounds.nodes,n,L.lib_size;now rewrite <-Eq).
 assert(Ct:k<=2*n)by(pose proof(L.file_budget lib 0 [])as K;cbn [L.total fold_right]in K;unfold k,rs,n;lia).
 assert(Vol:R.volume rs<=3*n)by(pose proof(B.file_volume lib 0 [])as V;cbn [R.volume fold_right]in V;unfold rs,n;lia).
 assert(Good:Forall(B.valid src)rs)by(unfold rs;apply B.all_fit;[eapply B.bounds_file;[exact(eq_sym Eq)|exact Width|apply L.file_legal,Scoped]|constructor]).
 set(end_:=node(New Finish)[directory w ds;bytes(digits w n);bytes(digits w k);o]).
 set(phaseR:=node(New Surveyed)[bytes z;bytes(digits w n);tail;o]).
 set(phaseC:=node(New Compiled)[bytes z;bytes z;bytes(digits w n);tail;o]).
 set(phaseN:=node(New Numbered)[bytes z;tail;o]).
 pose proof(@numbered U w x phaseN ltac:(unfold n in Ns;lia))as NumTrace;rewrite Ns in NumTrace.
 destruct(@compiled U w src x lib phaseC(eq_sym Eq)Width Scoped)as[fee[Compile CB]];fold rs in Compile.
 pose proof(@surveyed U w src rs phaseR ltac:(unfold n,k in *;lia))as Read;cbn zeta in Read;fold k ds in Read.
 pose proof(@evaluated U w src rs tail end_ SW Good)as Eval;cbn zeta in Eval;set(es:=R.all_events src rs [])in *.
 exists(O.timing z+(1+(O.fee w x+(1+(O.timing z+(1+(fee+(1+(1+(R.total_cost w rs+(1+M.cost w es)))))))))));split.
 - eapply W.link;[apply copying|];eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[exact NumTrace|].
   eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply copying|];eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[exact Compile|];eapply W.step;[apply W.firing;reflexivity|];eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[exact Read|];eapply W.step;[apply W.firing;reflexivity|exact Eval].
 - unfold O.timing,z;rewrite digits_length;apply complete_arithmetic.
   + unfold A.budget in CB;rewrite Ns in CB;exact CB.
   + rewrite <-Ns;apply O.cost.
   + eapply Nat.le_trans;[apply R.cost|apply Nat.add_le_mono_l,Nat.mul_le_mono_l;exact Vol].
   + eapply Nat.le_trans;[apply M.work|apply Nat.add_le_mono_r,Nat.mul_le_mono_l];unfold es;rewrite R.text_count;cbn [length];unfold k in Ct;lia.
Qed.
Print Assumptions shared_arguments.
