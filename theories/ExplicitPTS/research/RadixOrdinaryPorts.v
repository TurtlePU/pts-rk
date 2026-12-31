From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Framing NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixArgumentMachine RadixOrdinaryForest RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module A:=RadixArgumentMachine. Module O:=RadixOperandOwner. Module L:=RadixArgumentLayout. Module W:=RadixBackendWire.
Inductive cmd:Set:=Visit|Done|Erase|Frame(op:ClosedTarget.op)(arity visited:T.degree).
Inductive label:Set:=K(s:A.symbol)|New(c:cmd).
Definition pos s:=match s with K k=>A.pos k|New Done=>true|_=>false end.
Definition aux s:=match s with K k=>A.aux k|New Erase=>2|New(Frame _ d _)=>S(T.width d)|_=>1 end.
Definition sc {U:Set} k(xs:list(term label U)):=node(K(A.C k))xs.
Definition c {U:Set} k(xs:list(term label U)):=node(New k)xs.
Definition bytes {U:Set} v:=rename K(@A.bytes U v).
Definition source {U:Set} w i x:=rename K(@A.source U w i x).
Definition drawn {U:Set} w src e:=rename K(@A.drawing U w src e).
Definition atom s:=match F.tag_of s with rGlobal _=>A.Global|rVar _=>A.Index|_=>A.Sort end.
Definition v:=@var label nat.
Definition complete {U:Set} id x(o:term label U):=equation(c Done[sc A.Owner[id;x]])o.
Definition joined {U:Set} op(xs:list(term label U)):=match xs with
 |[a;b]=>sc(A.Op op)[a;b]|[a;b;d]=>sc(A.Op op)[a;sc(A.Op prod_tag)[b;d]]
 |[a;b;d;e]=>sc(A.Op op)[a;sc(A.Op prod_tag)[b;sc(A.Op prod_tag)[d;e]]]
 |a::_=>a|[]=>sc A.Nil[]end.
Definition feed {U:Set} op d i id (ready todo:list(term label U)) o:=match todo with
 |[]=>complete id(joined op ready)o|x::xs=>equation x(c Visit[c(Frame op d i)(id::ready++xs++[o])])end.
Definition subsume s d:=let k:=T.width d in match d with
 |T.Zero=>complete(v 0)(sc(A.Lit(atom s))[v 1])(v 2)
 |_=>equation(v 1)(c Erase[v 2;c Visit[c(Frame(RadixOrdinaryForest.op_of s)d T.Zero)(v 0::map v(seq 3(k-1))++[v(k+2)])]])end.
Definition resume op d i:=let k:=T.width d in let j:=T.width i in
 feed op d(O.next i)(v 1)(map v(seq 2 j)++[v 0])(map v(seq(2+j)(k-S j)))(v(S k)).
Definition table(p n:label):option(graph label nat):= match p,n with
 |K(A.Orig(O.C(O.Owned s d))),New Visit=>Some(subsume s d)
 |K(A.Orig(O.Keep RadixOperandPorts.End)),New Erase=>Some(equation(v 0)(v 1))
 |K(A.Orig(O.Keep(RadixOperandPorts.Bit _))),New Erase=>Some(equation(v 0)(c Erase[v 1;v 2]))
 |New Done,New(Frame op d i)=>if T.width i<?T.width d then Some(resume op d i)else None
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?6)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try(destruct p,n;reflexivity);destruct n;try reflexivity;
 repeat match goal with p:A.symbol|-_=>destruct p|p:cmd|-_=>destruct p|s:O.symbol|-_=>destruct s|s:O.cmd|-_=>destruct s|s:RadixOperandPorts.symbol|-_=>destruct s|d:T.degree|-_=>destruct d end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P0 N] F0] B] G] Bnd];repeat split;auto using conservation,internal_ok. Qed.
Lemma erase {U:Set} bs(x y:term label U):W.path pos table(equation(bytes bs)(c Erase[x;y]))(S(length bs))(S(length bs))(equation x y).
Proof. induction bs;[apply W.one,W.firing;reflexivity|cbn[length];eapply W.step with(v:=1);[apply W.firing;reflexivity|exact IHbs]]. Qed.
Definition start {U:Set} w i x(o:term label U):=equation(source w i x)(c Visit[o]).
Definition finish {U:Set} w src i x(o:term label U):=equation(c Done[drawn w src(RadixOrdinaryForest.project x i)])o.
Fixpoint cost x:=match x with N0 _ _=>1|N1 _ v a=>1+(S(length v)+(cost a+1))
 |N2 _ v a b=>1+(S(length v)+(cost a+(1+(cost b+1))))
 |N3 _ v a b d=>1+(S(length v)+(cost a+(1+(cost b+(1+(cost d+1))))))
 |N4 _ v a b d e=>1+(S(length v)+(cost a+(1+(cost b+(1+(cost d+(1+(cost e+1))))))))end.
Lemma lit s v src:length v=src->forall(U:Set),sc(A.Lit(atom s))[bytes v]=@drawn U 0 src(L.Leaf(RadixOrdinaryForest.atom_of s(number v))).
Proof. intros <- U;unfold drawn,atom,RadixOrdinaryForest.atom_of;destruct(F.tag_of s);cbn[A.drawing A.item];rewrite O.canon;reflexivity. Qed.
Theorem project_words {U:Set} w src x:T.width_ok src(@drawing U x)->forall i(o:term label U),W.path pos table(start w i x o)(cost x)(cost x)(finish w src i x o).
Proof. induction x;intros Width i o;RadixArgumentCompile.children_width Width;cbn[cost].
 1:{ eapply W.one,W.firing;unfold finish;cbn[RadixOrdinaryForest.project drawn A.drawing A.owner rename map];
   unfold start,source,A.source;cbn [O.owned];unfold O.row,O.ctl,c;cbn [encounter table pos A.pos O.pos rename map sub_graph sub_term subsume complete];
   assert(E:digits src(number v0)=v0)by(rewrite <-WordLength;apply O.canon);unfold RadixOrdinaryForest.atom_of,atom;destruct(F.tag_of s);cbn [A.item];rewrite E;reflexivity. }
 all:eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.link;[apply erase|].
 all:repeat first[apply W.one,W.firing;reflexivity|eapply W.link;[first[apply IHx|apply IHx1|apply IHx2|apply IHx3|apply IHx4];assumption|];try(eapply W.step with(v:=1);[apply W.firing;reflexivity|])].
all:apply W.idle. Qed.
Lemma budget w x:RadixOperandTokenSafe.uniform w x->cost x<=(w+6)*RadixOrdinaryForest.count x.
Proof. induction x;cbn [RadixOperandTokenSafe.uniform cost];intro U;repeat match goal with H:_ /\ _|-_=>destruct H end;
 repeat match goal with IH:?P->_,H:?P|-_=>specialize(IH H)end;unfold RadixOrdinaryForest.count in *;cbn [logical CompactRecords.nodes]in *;nia. Qed.
Print Assumptions project_words.
Print Assumptions signature.
