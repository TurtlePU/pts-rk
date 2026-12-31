From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Vectors.Fin Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixSerialCatalogPorts RadixAtlasWidth RadixSerialGauge RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.


Definition src s:=RadixSerialCatalogPorts.Back(RadixAtlasPorts.Forest(RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K s))))).
Definition sort_view x:=match x with
 |RadixSerialCatalogPorts.Back(RadixAtlasPorts.Forest(RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K s)))))=>Some s|_=>None end.
Definition dir d:=RadixSerialCatalogPorts.Front(RadixSerialCatalogPorts.fin(RadixPositionPorts.Old(RadixPositionPorts.head d))).
Definition dir_view x:=match x with RadixSerialCatalogPorts.Front y=>match RadixSerialCatalogPorts.fout y with Some(RadixPositionPorts.Old h)=>RadixPositionPorts.view h|_=>None end|_=>None end.
Lemma dir_exact x d:dir_view x=Some d->dir d=x.
Proof. destruct x as[x|x];[unfold dir_view|discriminate];destruct(RadixSerialCatalogPorts.fout x)as[[h|h|h]|]eqn:E;try discriminate;intro V;unfold dir;rewrite(RadixPositionPorts.faithful _ V);now rewrite(RadixSerialCatalogPorts.fin_exact _ E). Qed.
Lemma sort_exact x s:sort_view x=Some s->src s=x.
Proof. destruct x as[x|[x|[[x|[[x|x]|x]|x]|x]|x|x]];try discriminate;intro E;now injection E as <-. Qed.
Inductive cmd:Set:=Prepare|Held|After|Ready|Run.
Inductive destination:Set:=Data(s:RadixPorts.symbol)|Distribute|Compile.
Definition dest_pos t:=match t with Data s=>RadixPorts.positive s|_=>false end.
Definition dest_aux t:=match t with Data s=>RadixPorts.aux s|_=>1 end.
Section Feed.
Variable b:nat.
Inductive label:Set:=Front(s:RadixSerialCatalogPorts.label)|Native(s:destination)|Gauge(t:RadixSerialGauge.label b)|Width(t:RadixAtlasWidth.cmd)|C(c:cmd).
Definition aw s:=match s with RadixAtlasWidth.K k=>Front(src k)|RadixAtlasWidth.Out k=>Native(Data k)|RadixAtlasWidth.C k=>Width k end.
Definition gg(s:RadixSerialGauge.label b):=match s with RadixSerialGauge.End _=>Front(dir(RadixPositionPorts.End RadixPositionPorts.Dir))|RadixSerialGauge.Bit _ z=>Front(dir(RadixPositionPorts.Bit RadixPositionPorts.Dir z))
 |RadixSerialGauge.ZEnd _=>Front(src RadixPorts.EndKey)|RadixSerialGauge.ZBit _=>Front(src(RadixPorts.Digit false))
 |RadixSerialGauge.WEnd _=>Native(Data RadixPorts.EndKey)|RadixSerialGauge.WBit _=>Native(Data(RadixPorts.Digit false))|_=>Gauge s end.
Definition pos k:=match k with Front s=>RadixSerialCatalogPorts.pos s|Native s=>dest_pos s|Gauge s=>RadixSerialGauge.pos s|Width s=>RadixAtlasWidth.pos(RadixAtlasWidth.C s)|C Held=>true|C _=>false end.
Definition aux k:=match k with Front s=>RadixSerialCatalogPorts.aux s|Native s=>dest_aux s|Gauge s=>RadixSerialGauge.aux s|Width s=>RadixAtlasWidth.aux(RadixAtlasWidth.C s)
 |C Prepare=>3|C Held=>9|C After|C Ready=>5|C Run=>4 end.
Lemma ap s:pos(aw s)=RadixAtlasWidth.pos s. Proof. destruct s;reflexivity. Qed.
Lemma aa s:aux(aw s)=RadixAtlasWidth.aux s. Proof. destruct s;reflexivity. Qed.
Lemma gp s:pos(gg s)=RadixSerialGauge.pos s. Proof. destruct s;reflexivity. Qed.
Lemma ga s:aux(gg s)=RadixSerialGauge.aux s. Proof. destruct s;reflexivity. Qed.
Definition c {X:Set} k(xs:list(term label X)):=node(C k)xs.
Definition gw {X:Set} k(xs:list(term label X)):=node(gg k)xs.
Definition op {X:Set} k(xs:list(term label X)):=node(Width k)xs.
Definition v:=@var label nat.
Definition pair {X:Set}(x y:term label X):=node(Native(Data RadixPorts.Single))[x;y].
Definition start:=equation(v 10)(gw(RadixSerialGauge.Skip b(Fin.FS(Fin.FS Fin.F1)))[c Prepare[v 0;v 3;c Held[v 1;v 2;v 4;v 5;v 6;v 7;v 8;v 9;v 11]]]).
Definition ext p n:=match p,n with RadixSerialCatalogPorts.Back(RadixAtlasPorts.Forest(RadixForestPorts.C RadixForestPorts.Done)),RadixSerialCatalogPorts.Back(RadixAtlasPorts.C RadixAtlasPorts.Park)=>Some start|_,_=>None end.
Definition hand p n:option(graph label nat):=match p,n with
 |Gauge(RadixSerialGauge.Built _),Prepare=>Some(equation(v 4)(op RadixAtlasWidth.WalkAtlas[v 2;c After[v 5;v 1;v 3;v 0;v 6]]))
 |Width RadixAtlasWidth.Pair,After=>Some(equation(v 2)(op RadixAtlasWidth.Resize[v 0;c Ready[v 1;v 3;v 4;v 5;v 6]]))
 |Width RadixAtlasWidth.Pair,Ready=>Some(equation(pair(v 2)(pair(v 1)(v 3)))(node(Native Distribute)[node(Native Compile)[c Run[v 0;v 4;v 5;v 6]]]))
 |_,_=>None end.
Definition wread p:=match p with Front x=>option_map RadixAtlasWidth.K(sort_view x)|Width x=>Some(RadixAtlasWidth.C x)|_=>None end.
Definition gread p:=match p with Front x=>match dir_view x with Some(RadixPositionPorts.End RadixPositionPorts.Dir)=>Some(RadixSerialGauge.End b)|Some(RadixPositionPorts.Bit RadixPositionPorts.Dir z)=>Some(RadixSerialGauge.Bit b z)|_=>None end
 |Gauge(RadixSerialGauge.Built _)=>Some(RadixSerialGauge.Built b)|_=>None end.
Definition wide p s:=match wread p with Some x=>option_map(place aw)(RadixAtlasWidth.table x(RadixAtlasWidth.C s))|_=>None end.
Definition gauge p t:=match gread p with Some x=>option_map(place gg)(RadixSerialGauge.table x t)|_=>None end.
Definition table p n:=match n with
 |Front y=>match p with Front x=>match RadixSerialCatalogPorts.table(S b)x y with Some h=>Some(place Front h)|None=>ext x y end|_=>None end
 |Native _=>None
 |Width y=>wide p y|Gauge y=>gauge p y|C y=>hand p y end.
Lemma fhit p n h:RadixSerialCatalogPorts.table(S b)p n=Some h->table(Front p)(Front n)=Some(place Front h).
Proof. intro H;unfold table;now rewrite H. Qed.
Lemma whit p n h:RadixAtlasWidth.table p n=Some h->table(aw p)(aw n)=Some(place aw h).
Proof. destruct n as[n|n|n].
 1,2: destruct p as[p|p|p];destruct p,n;repeat match goal with t:bool|-_=>destruct t end;discriminate.
 destruct p as[p|p|p].
 - intro E;change(option_map(place aw)(RadixAtlasWidth.table(RadixAtlasWidth.K p)(RadixAtlasWidth.C n))=Some(place aw h));now rewrite E.
 - discriminate.
 - intro E;change(option_map(place aw)(RadixAtlasWidth.table(RadixAtlasWidth.C p)(RadixAtlasWidth.C n))=Some(place aw h));now rewrite E. Qed.
Lemma ghit p n h:RadixSerialGauge.table p n=Some h->table(gg p)(gg n)=Some(place gg h).
Proof. destruct p,n;try discriminate;intro E;lazymatch type of E with ?t=Some h=>
 change(option_map(place gg)t=Some(place gg h));now rewrite E end. Qed.
Definition valid p n h:=pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=24+S b.
Lemma wc x p:wread x=Some p->aw p=x.
Proof. destruct x;try discriminate;cbn[wread];[destruct(sort_view s)as[k|]eqn:E;try discriminate;intro H;injection H as <-;unfold aw;now rewrite(sort_exact _ E)|intro H;now injection H as <-]. Qed.
Lemma gc x p:gread x=Some p->gg p=x.
Proof. destruct x;try discriminate.
 - unfold gread;destruct(dir_view s)as[[k|k z| | | |z| | |]|]eqn:E;try discriminate;destruct k;try discriminate;intro H;injection H as <-;unfold gg;now rewrite(dir_exact _ E).
 - destruct t;try discriminate;intro E;now injection E as <-. Qed.
Lemma wide_ok p n h:wide p n=Some h->valid p(Width n)h.
Proof. unfold wide;destruct(wread p)as[z|]eqn:D;try discriminate;destruct(RadixAtlasWidth.table z(RadixAtlasWidth.C n))as[r|]eqn:R;try discriminate;intro E;injection E as <-;rewrite <-(wc _ D).
 destruct(@embedded _ _ aw RadixAtlasWidth.pos pos RadixAtlasWidth.aux aux RadixAtlasWidth.table 8 z(RadixAtlasWidth.C n)r ap aa RadixAtlasWidth.signature R)as[L[N[V[B[A Z]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Lemma gauge_ok p n h:gauge p n=Some h->valid p(Gauge n)h.
Proof. unfold gauge;destruct(gread p)as[z|]eqn:D;try discriminate;destruct(RadixSerialGauge.table z n)as[r|]eqn:R;try discriminate;intro E;injection E as <-;rewrite <-(gc _ D).
 assert(gg n=Gauge n)as Eq by(destruct n;try reflexivity;destruct z;discriminate).
 rewrite <-Eq;destruct(@embedded _ _ gg (@RadixSerialGauge.pos b) pos (@RadixSerialGauge.aux b) aux (@RadixSerialGauge.table b) 12 z n r gp ga (@RadixSerialGauge.signature b) R)as[L[N[V[B[A Z]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?24)end.
Lemma checked_valid p n z h:checked p n z=true->z=Some h->valid p n h.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[L N] V] D] A] Z];unfold valid;repeat split;auto using conservation,internal_ok;lia. Qed.
Lemma hand_ok p n:checked p(C n)(hand p n)=true.
Proof. destruct p;try reflexivity;[destruct t|destruct t];destruct n;reflexivity. Qed.
Lemma ext_ok p n h:ext p n=Some h->valid(Front p)(Front n)h.
Proof. destruct p as[x|[x|[x|x]|x|x]],n as[y|[y|y|y|y]];try discriminate;destruct x,y;try discriminate;
 intro E;injection E as <-;apply(@checked_valid _ _ (Some start) _);reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros p n h E;destruct n as[n|n|n|n|n].
 - destruct p as[p|p|p|p|p];try discriminate;unfold table in E;destruct(RadixSerialCatalogPorts.table(S b)p n)as[r|]eqn:R;[|apply ext_ok,E].
   injection E as <-;destruct(@embedded _ _ Front RadixSerialCatalogPorts.pos pos RadixSerialCatalogPorts.aux aux(RadixSerialCatalogPorts.table(S b))(12+S b)p n r(fun _=>eq_refl)(fun _=>eq_refl)(RadixSerialCatalogPorts.signature(S b))R)as[L[N[V[B[A Z]]]]];repeat split;try assumption;lia.
 - discriminate.
 - apply gauge_ok,E.
 - apply wide_ok,E.
 - apply(@checked_valid _ _ _ _ (hand_ok p n)E). Qed.
End Feed.
Print Assumptions signature.
