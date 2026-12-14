From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixIndexHost RadixPositiveErase RadixSerialCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Resume|Expose|Result|EndTrue|Clean|Launch|Nil|Pair.
Definition polarity c:=match c with Expose|Nil|Pair=>true|_=>false end.
Definition arity c:=match c with Resume|Expose|Clean=>6|Result|EndTrue=>1|Launch|Pair=>2|Nil=>0 end.
Inductive gate:Set:=Built|Packed|Raw(h:NetWords.head)|Done|Internal(c:cmd).
Section Host.
Variable b:nat.
Inductive label:Set:=Old(s:RadixIndexHost.label b)|C(c:cmd)|GC(c:RadixPositiveErase.op).
Definition pos k:=match k with Old s=>RadixIndexHost.pos s|C c=>polarity c|GC c=>RadixPositiveErase.polarity c end.
Definition aux k:=match k with Old s=>RadixIndexHost.aux s|C c=>arity c|GC c=>RadixPositiveErase.arity c end.
Definition verdict s:=Old(RadixIndexJoin.Old(@RadixResolveHost.main b s)).
Definition source s:=Old(@RadixIndexHost.source b s).
Definition native s:=Old(@RadixIndexHost.native b s).
Definition master s:=Old(@RadixIndexHost.master b s).
Definition resolve s:=Old(RadixIndexJoin.Old(@RadixResolveHost.resolve b s)).
Definition seed s:=verdict(@RadixVerdictExecute.Base b(@RadixExecutePorts.seed b s)).
Definition wire s:=verdict(@RadixVerdictExecute.wire b s).
Definition data s:=source(@RadixMasterFeed.Front b(RadixSerialCatalog.dat s)).
Definition memory s:=verdict(RadixVerdictExecute.memory b s).
Definition c {A:Set} x(xs:list(term label A)):=node(C x)xs.
Definition v:=@var label nat.
Definition flag {A:Set} z(o:term label A):=equation(node(native(RadixLevelHost.Verdict(RadixVerdictPorts.Answer z)))[])o.
Definition start {A:Set} roots fg rw prog tok(o:term label A):=
 equation roots(node(wire(RadixVerdictWire.C RadixVerdictWire.Count))[node(wire(RadixVerdictWire.C RadixVerdictWire.CountReturn))[fg;rw;o;c Launch[prog;tok]]]).
Definition begin_ {A:Set} fg rw prog tok verdict_:=@equation label A tok(node(seed(RadixSeedFeed.C RadixSeedFeed.Begin))[fg;rw;node(native(RadixLevelHost.Drive RadixDriveRules.Loop))[prog;node(native(RadixLevelHost.Drive RadixDriveRules.Empty))[];verdict_]]).
Definition tag k:=match k with Built=>resolve(RadixResolvePorts.C RadixResolvePorts.Built)|Packed=>wire(RadixVerdictWire.R RadixVerdictWire.Packed)|Raw h=>data h|Done=>GC RadixPositiveErase.Done|Internal c=>C c end.
Definition seen(k:label):=match k with
 |Old(RadixIndexJoin.Old(RadixPortUnion.Right(RadixResolvePorts.C RadixResolvePorts.Built)))=>Some Built
 |Old(RadixIndexJoin.Old(RadixPortUnion.Left(@RadixVerdictExecute.Reply _ RadixVerdictWire.Packed)))=>Some Packed
 |Old(RadixIndexJoin.Old(RadixPortUnion.Left(@RadixVerdictExecute.Base _(@RadixExecutePorts.Old _(@RadixMasterPorts.Source _(@RadixMasterFeed.Front _(RadixSerialCatalogPorts.Front(RadixPoolSerial.Core x))))))))=>option_map Raw(RadixPoolSerial.head_at x)
 |GC RadixPositiveErase.Done=>Some Done|C c=>Some(Internal c)|_=>None end.
Lemma known k s:seen k=Some s->tag s=k.
Proof. unfold seen;repeat match goal with |- context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;
 try solve[intros E;injection E as <-;reflexivity].
 destruct(RadixPoolSerial.head_at _)as[h|]eqn:H;try discriminate;intros E;injection E as <-;
 unfold tag,data,source,RadixIndexHost.source,RadixVerdictExecute.source,RadixExecutePorts.source,RadixSerialCatalog.dat;
 rewrite <-(RadixPoolSerial.known_data _ H);reflexivity. Qed.
Definition row k n:option(graph label nat):=match k,n with
 |Built,Resume=>Some(equation(c Expose[v 0;v 5;v 6;v 7;v 8;c Pair[v 1;c Pair[v 2;c Pair[v 3;c Pair[v 4;v 9]]]]])(v 10))
 |Internal Expose,Result=>Some(RadixPositiveErase.batch GC[v 5](c Clean[v 0;v 1;v 2;v 3;v 4;v 6]))
 |Done,Clean=>Some(start(v 0)(v 3)(v 4)(v 1)(v 2)(v 5))
 |Packed,Launch=>Some(begin_(v 0)(v 1)(v 3)(v 4)(v 2))
 |Raw NetWords.E,Result=>Some(flag false(v 0))|Raw(NetWords.Digit true),Result=>Some(equation(v 0)(c EndTrue[v 1]))
 |Raw NetWords.E,EndTrue=>Some(flag true(v 0))|_,_=>None end.
Definition table x y:option(graph label nat):=match y with
 |Old n=>match x with Old p=>option_map(place Old)(RadixIndexHost.table p n)|_=>None end
 |C n=>match seen x with Some k=>row k n|_=>None end
 |GC RadixPositiveErase.Erase=>if pos x && (aux x<=?4)then Some(RadixPositiveErase.template GC(aux x))else None
 |GC RadixPositiveErase.Pending=>match x with GC RadixPositiveErase.Done=>Some(RadixPositiveErase.restart GC)|_=>None end|_=>None end.
Definition legal k n g:=pos k=true /\pos n=false /\Permutation(free_names g)(seq 0(aux k+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=24+S b.
Lemma checked k n g:row k n=Some g->legal(tag k)(C n)g.
Proof. destruct k as[| |h| |u],n;try discriminate;try destruct h;try destruct b0;try destruct u;try discriminate;
 intros E;injection E as <-;unfold legal;repeat split;try reflexivity;try solve[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia]. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros x [n|n|[| |]]g E.
 - destruct x as[x|c|c];try discriminate;cbn[table]in E;destruct(RadixIndexHost.table x n)as[z|]eqn:R;try discriminate;injection E as <-;
   exact(@embedded _ _ Old (@RadixIndexHost.pos b) pos (@RadixIndexHost.aux b) aux (@RadixIndexHost.table b)(24+S b)x n z(fun _=>eq_refl)(fun _=>eq_refl)(@RadixIndexHost.signature b)R).
 - cbn[table]in E;destruct(seen x)as[k|]eqn:K;try discriminate;rewrite <-(known _ K);apply checked,E.
 - cbn[table]in E;destruct(pos x&&(aux x<=?4))eqn:C0;try discriminate;injection E as <-;apply andb_true_iff in C0 as[P V];apply Nat.leb_le in V;
   destruct(@RadixPositiveErase.template_ok _ GC aux 4(aux x)(fun _=>eq_refl)V)as[L[A[B Z]]];repeat split;try assumption;try reflexivity;lia.
 - discriminate.
 - destruct x as[x|x|[| |]];try discriminate;injection E as <-;repeat split;try reflexivity;cbn;lia. Qed.
Lemma keep s t:table(Old s)(Old t)=option_map(place Old)(RadixIndexHost.table s t). Proof. reflexivity. Qed.
Lemma native_table s t:table(native s)(native t)=option_map(place native)(RadixLevelHost.table s t).
Proof. unfold native;rewrite keep,RadixIndexHost.native_table;destruct(RadixLevelHost.table s t);cbn[option_map];[rewrite place_twice|];reflexivity. Qed.
Lemma master_table s t:table(master s)(master t)=option_map(place master)(RadixScatterNextMaster.table s t).
Proof. unfold master;rewrite keep,RadixIndexHost.master_table;destruct(RadixScatterNextMaster.table s t);cbn[option_map];[rewrite place_twice|];reflexivity. Qed.
Lemma source_hit p n g:RadixMasterFeed.table p n=Some g->table(source p)(source n)=Some(place source g).
Proof. intro H;unfold source;rewrite keep,(RadixIndexHost.source_hit _ _ H);cbn[option_map];now rewrite place_twice. Qed.
Lemma verdict_hit p n g:RadixVerdictExecute.table p n=Some g->table(verdict p)(verdict n)=Some(place verdict g).
Proof. intro H;unfold verdict;rewrite keep;etransitivity;[exact(f_equal (option_map (@place _ _ Old nat)) (@RadixIndexHost.keep b p n g H))|cbn[option_map];now rewrite place_twice]. Qed.
Lemma wire_hit p n g:RadixVerdictWire.table p n=Some g->table(wire p)(wire n)=Some(place wire g).
Proof. intro H;pose proof(@verdict_hit _ _ _ (@RadixVerdictExecute.wire_hit b _ _ _ H))as X;now rewrite place_twice in X. Qed.
Lemma seed_hit p n g:RadixSeedFeed.table p n=Some g->table(seed p)(seed n)=Some(place seed g).
Proof. intro H;pose proof(@RadixExecutePorts.seed_hit b _ _ _ H)as X;
 assert(E:RadixVerdictExecute.table(@RadixVerdictExecute.Base b(@RadixExecutePorts.seed b p))(@RadixVerdictExecute.Base b(@RadixExecutePorts.seed b n))=Some(place(fun s=>@RadixVerdictExecute.Base b(@RadixExecutePorts.seed b s))g))by(rewrite RadixVerdictExecute.base_table,X;cbn[option_map];now rewrite place_twice);
 pose proof(@verdict_hit _ _ _ E)as Y;now rewrite place_twice in Y. Qed.
End Host.
Print Assumptions signature.
