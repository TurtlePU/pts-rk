From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixViewArithmetic RadixScatterNextAtlasStream RadixBackendWire SparseViewNames OccurrenceViews.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module M:=RadixViewArithmetic.
Module R:=RadixPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Walk|Unpack|Gap|Added|Push|LastGap|Measure|Seal|Reverse|Finish|View|Output.
Inductive label:Set:=K(s:M.label)|C(s:cmd).
Definition pos k:=match k with K s=>M.pos s|C View|C Output=>true|_=>false end.
Definition aux k:=match k with K s=>M.aux s|C Walk=>8|C Unpack|C Gap|C Added|C Push=>9|C LastGap=>6|C Measure=>5
 |C Seal|C Finish|C Output=>4|C Reverse=>2|C View=>1 end.
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(K(M.K s))xs.
Definition math_ {U:Set} s(xs:list(term label U)):=node(K(M.C s))xs.
Definition v:=@var label nat.
Definition nil {U:Set}:term label U:=k R.EndKey[].
Definition cons_ {U:Set} (x xs:term label U):=k R.Branch[x;xs].
Definition cell {U:Set}(s n:term label U):=k R.Single[s;n].
Definition calc {U:Set} m carry x y(o:term label U):=equation x(math_(M.Calc m carry)[y;o]).
Definition walk {U:Set} hs cur sum limit pin pad cap acc(o:term label U):=equation hs(c Walk[cur;sum;limit;pin;pad;cap;acc;o]).
Definition back {U:Set} xs acc(o:term label U):=equation xs(c Reverse[acc;o]).
Definition table(p n:label):option(graph label nat):=match n,p with
 |K n,K p=>option_map(place K)(M.table p n)
 |C Walk,K(M.K R.Branch)=>Some(equation(v 0)(c Unpack[v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9]))
 |C Unpack,K(M.K R.Single)=>Some(calc M.Gap false(v 0)(v 3)(c Gap[v 1;v 2;v 4;v 5;v 6;v 7;v 8;v 9;v 10]))
 |C Gap,K(M.C(M.Result M.Gap))=>Some(calc M.Add true(v 5)(v 1)(c Added[v 3;v 4;v 6;v 7;v 8;v 9;cell(v 0)(v 2);v 10;v 11]))
 |C Added,K(M.C(M.Result M.Add))=>Some(equation(v 4)(math_(M.Marker true)[c Push[v 1;v 2;v 0;v 3;v 5;v 6;v 7;v 8;v 9]]))
 |C Push,K(M.C M.Marked)=>Some(walk(v 4)(v 3)(v 5)(v 6)(v 0)(v 7)(v 8)(cons_(cell(v 1)(v 2))(cons_(v 9)(v 10)))(v 11))
 |C Walk,K(M.K R.EndKey)=>Some(calc M.Gap false(v 2)(v 0)(c LastGap[v 1;v 3;v 4;v 5;v 6;v 7]))
 |C LastGap,K(M.C(M.Result M.Gap))=>Some(calc M.Add false(v 3)(v 1)(c Measure[v 4;v 5;v 6;cons_(cell(v 0)(v 2))(v 7);v 8]))
 |C Measure,K(M.C(M.Result M.Add))=>Some(calc M.Pad false(v 3)(v 0)(c Seal[v 1;v 2;v 4;v 5]))
 |C Seal,K(M.C(M.Result M.Pad))=>Some(back(v 5)(cons_(cell(v 4)(v 2))nil)(c Finish[v 3;v 0;v 1;v 6]))
 |C Reverse,K(M.K R.Branch)=>Some(back(v 1)(cons_(v 0)(v 2))(v 3))
 |C Reverse,K(M.K R.EndKey)=>Some(equation(c View[v 0])(v 1))
 |C Finish,C View=>Some(equation(c Output[v 0;v 1;v 2;v 3])(v 4))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(M.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?7)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[p|p]|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with m:M.op|-_=>destruct m end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 7.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(M.table p n)as[z|]eqn:R0;try discriminate;injection E as <-;
   destruct(@embedded _ _ K M.pos pos M.aux aux M.table 5 p n z(fun _=>eq_refl)(fun _=>eq_refl)M.signature R0)as[L[R1[V[D[A Z]]]]];repeat split;auto;lia.
 - pose proof(local(K p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
 - discriminate.
 - pose proof(local(C p)(C n))as H;cbn[checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {U:Set} bs:=rename K(@M.word U bs).
Definition field {U:Set} f x:term label U:=word(digits f x).
Fixpoint view {U:Set} f(xs:list(nat*nat)):term label U:=match xs with []=>nil|(a,b)::tl=>cons_(cell(field f a)(field f b))(view f tl)end.
Definition ctl {U:Set} f hs cur sum limit pin pad cap acc(o:term label U):=walk(view f hs)(field f cur)(field f sum)(field f limit)(field f pin)(field f pad)(field f cap)(view f acc)o.
Definition output {U:Set} f xs pin cap total(o:term label U):=equation(c Output[view f xs;field f pin;field f cap;field f total])o.
Lemma ground {U V:Set} bs(f:U->term label V):sub_term f(rename K(@M.word U bs))=word bs.
Proof. induction bs;[reflexivity|change(k(R.Digit a)[sub_term f(rename K(M.word bs))]=k(R.Digit a)[word bs]);now rewrite IHbs]. Qed.
Definition ret {U:Set} m f x y z(o:term label U):=equation(math_(M.Result m)(M.outputs m(field f x)(field f y)(field f z)))o.
Lemma arithmetic {U:Set} m f x y carry(o:term label U):M.fits m f x y carry->W.path pos table(calc m carry(field f x)(field f y)o)(3*f+2)(3*f+2)(ret m f x y(M.value m x y carry)o).
Proof. intro Fit;pose proof(@M.exact unit m f x y carry(var tt)Fit)as P.
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)M.pos pos M.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 destruct m;cbn[graft M.calc M.ret M.c M.outputs place rename sub_graph sub_term map]in G;now rewrite !ground in G. Qed.
Lemma marker {U:Set} f p(o:term label U):W.path pos table(equation(field f p)(math_(M.Marker true)[o]))(1+2*f)(1+2*f)
 (equation(math_ M.Marked[field f p;field f p;field f 1])o).
Proof. pose proof(@M.marker unit(digits f p)true(var tt))as P;rewrite digits_length,M.flag_digits in P.
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)M.pos pos M.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G.
 cbn[graft M.c place rename sub_graph sub_term map]in G;now rewrite !ground in G. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma reverse {U:Set} f xs:forall acc(o:term label U),W.path pos table(back(view f xs)(view f acc)o)(S(length xs))(S(length xs))
 (equation(c View[view f(rev xs++acc)])o).
Proof. induction xs as[|[s n]xs IH];intros;[fire|]. cbn[rev];rewrite <-app_assoc;cbn[List.app].
 eapply W.step with(v:=1)(n:=S(length xs))(w:=S(length xs));[apply W.firing;reflexivity|exact(IH((s,n)::acc)o)]. Qed.
Fixpoint ordered cur limit hs:=match hs with []=>cur<=limit|(p,e)::tl=>cur<=p /\ p<e /\ ordered e limit tl end.
Lemma endpoints cur lim hs:ordered cur lim hs->cur<=lim.
Proof. revert cur;induction hs as[|[p e]hs IH];intros cur H;[exact H|destruct H as[P[E H]];pose proof(IH e H);lia]. Qed.
Fixpoint gaps pin cur limit hs:=match hs with []=>[(cur,limit-cur)]|(p,e)::tl=>(cur,p-cur)::(pin,1)::gaps pin e limit tl end.
Lemma budget hs:forall pin cur lim,ordered cur lim hs->SparseViewNames.extent(gaps pin cur lim hs)<=lim-cur.
Proof. induction hs as[|[p e]hs IH];intros;[cbn;lia|destruct H as[P[E H]];pose proof(IH pin e lim H);pose proof(@endpoints e lim hs H);change(p-cur+(1+SparseViewNames.extent(gaps pin e lim hs))<=lim-cur);lia]. Qed.
Definition pad src cap xs:=xs++[(src,cap-SparseViewNames.extent xs)].
Lemma emit_hit {U:Set} f p e hs cur sum limit pin pad0 cap acc(o:term label U):
 cur<=p->p<2^f->sum+(p-cur)+1<2^f->
 exists d,W.path pos table(ctl f((p,e)::hs)cur sum limit pin pad0 cap acc o)d d
 (ctl f hs e (sum+(p-cur)+1)limit pin pad0 cap((pin,1)::(cur,p-cur)::acc)o) /\ d<=8*f+10.
Proof. intros CP P S0.
 assert(F:M.fits M.Gap f p cur false)by(unfold M.fits;cbn[Nat.b2n];lia).
 assert(G:M.fits M.Add f sum(p-cur)true)by(unfold M.fits;cbn[Nat.b2n];lia).
 eexists;split.
 - step1;step1;eapply W.link;[apply (@arithmetic U M.Gap f p cur false _ F)|].
   unfold M.value;cbn[Nat.b2n];rewrite Nat.add_0_r;step1;eapply W.link;[apply(@arithmetic U M.Add f sum(p-cur)true _ G)|].
   step1;eapply W.link;[apply(@marker U f pin)|fire].
 - lia.
Qed.
Lemma terminate {U:Set} f cur sum limit pin pad0 cap acc(o:term label U):cur<=limit->limit<2^f->cap<2^f->sum+(limit-cur)<=cap->
 exists d,W.path pos table(ctl f [] cur sum limit pin pad0 cap acc o)d d
 (output f(rev acc++[(cur,limit-cur);(pad0,cap-(sum+(limit-cur)))])pin cap(sum+(limit-cur))o) /\ d<=9*f+length acc+14.
Proof. intros CL Lim Cap S0;set(g:=limit-cur);set(total:=sum+g).
 assert(F:M.fits M.Gap f limit cur false)by(unfold M.fits;cbn[Nat.b2n];lia).
 assert(G:M.fits M.Add f sum g false)by(unfold M.fits,g;cbn[Nat.b2n];lia).
 assert(H:M.fits M.Pad f cap total false)by(unfold M.fits,total,g;cbn[Nat.b2n];lia).
 eexists;split.
 - step1;eapply W.link;[apply(@arithmetic U M.Gap f limit cur false _ F)|].
   unfold M.value;cbn[Nat.b2n];rewrite Nat.add_0_r;fold g;step1;eapply W.link;[apply(@arithmetic U M.Add f sum g false _ G)|].
   unfold M.value;cbn[Nat.b2n];rewrite Nat.add_0_r;fold total;step1;eapply W.link;[apply(@arithmetic U M.Pad f cap total false _ H)|].
   unfold M.value;cbn[Nat.b2n];rewrite Nat.add_0_r;step1;eapply W.link;[apply(@reverse U f((cur,g)::acc)[(pad0,cap-total)])|].
   cbn[rev];rewrite <-app_assoc;fire.
 - cbn[length];lia.
Qed.
Theorem scan {U:Set} f hs:forall cur sum limit pin pad0 cap acc(o:term label U),
 ordered cur limit hs->limit<2^f->cap<2^f->sum+(limit-cur)<=cap->exists d,W.path pos table
 (ctl f hs cur sum limit pin pad0 cap acc o)d d
 (output f(rev acc++(gaps pin cur limit hs++[(pad0,cap-(sum+SparseViewNames.extent(gaps pin cur limit hs)))]))
 pin cap(sum+SparseViewNames.extent(gaps pin cur limit hs))o) /\ d<=(8*f+12)*length hs+9*f+length acc+14.
Proof. induction hs as[|[p e]hs IH];intros cur sum limit pin pad0 cap acc o Ordered Lim Cap Len.
 - destruct(@terminate U f cur sum limit pin pad0 cap acc o Ordered Lim Cap Len)as[d[P Bound]];exists d.
   cbn[gaps SparseViewNames.extent SparseViewNames.widths map snd fold_right List.app length];rewrite Nat.add_0_r;split;[exact P|lia].
 - destruct Ordered as[CP[PE Tail]];pose proof(@endpoints e limit hs Tail)as EL.
   destruct(@emit_hit U f p e hs cur sum limit pin pad0 cap acc o CP ltac:(lia) ltac:(lia))as[d[P D]].
   destruct(IH e(sum+(p-cur)+1)limit pin pad0 cap((pin,1)::(cur,p-cur)::acc)o Tail Lim Cap ltac:(lia))as[k[Q K0]].
   assert(Extent:SparseViewNames.extent(gaps pin cur limit((p,e)::hs))=(p-cur)+1+SparseViewNames.extent(gaps pin e limit hs)).
   { change(p-cur+(1+SparseViewNames.extent(gaps pin e limit hs))=p-cur+1+SparseViewNames.extent(gaps pin e limit hs));lia. }
   exists(d+k);split.
   + eapply W.link;[exact P|]. rewrite Extent;replace(sum+(p-cur+1+SparseViewNames.extent(gaps pin e limit hs)))with(sum+(p-cur)+1+SparseViewNames.extent(gaps pin e limit hs))by lia.
     cbn[rev]in Q;repeat rewrite <-app_assoc in Q;cbn[List.app]in Q;exact Q.
   + cbn[length]in *;nia.
Qed.
Theorem padded_view {U:Set} f hs cur limit pin pad0 cap(o:term label U):ordered cur limit hs->limit<2^f->cap<2^f->limit-cur<=cap->
 exists d,W.path pos table(ctl f hs cur 0 limit pin pad0 cap [] o)d d
 (output f(pad pad0 cap(gaps pin cur limit hs))pin cap(SparseViewNames.extent(gaps pin cur limit hs))o) /\ d<=(8*f+12)*length hs+9*f+14.
Proof. intros Ordered Lim Cap Budget;destruct(@scan U f hs cur 0 limit pin pad0 cap [] o Ordered Lim Cap Budget)as[d[P B]];exists d;split;[exact P|cbn[length]in B;lia]. Qed.
Lemma catalog_wire {A:Set} f xs:@view A f xs=rename(fun s=>K(M.K s))(RadixScatterNextAtlasStream.view_wire f xs).
Proof. induction xs as[|[s n]xs IH];[reflexivity|cbn[view RadixScatterNextAtlasStream.view_wire RadixScatterNextAtlasStream.cons_ rename map];rewrite IH;f_equal;f_equal;
 unfold field,word,M.word,RadixScatterNextAtlasStream.entry,RadixScatterNextAtlasStream.field,cell,k;cbn[rename map];rewrite !RAMPortFusion.rename_twice;reflexivity]. Qed.
Print Assumptions padded_view.
Print Assumptions catalog_wire.
Print Assumptions signature.
