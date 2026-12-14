From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortFusion RAMPortAlgebra RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPositionPorts RadixSliceRows RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Inductive dat:Set:=AbsoluteEnd|AbsoluteBit(b:bool)|EmptyList|IDCell|SpanCell|TokenEnd|TokenBit(b:bool)|WordNil|WordCons.
Definition old_head z:=match z with AbsoluteEnd=>RadixPositionPorts.head(RadixPositionPorts.End RadixPositionPorts.Span)|AbsoluteBit b=>RadixPositionPorts.head(RadixPositionPorts.Bit RadixPositionPorts.Span b)
 |EmptyList=>RadixPositionPorts.head RadixPositionPorts.Nil|IDCell=>RadixPositionPorts.head RadixPositionPorts.Cons|SpanCell=>RadixPositionPorts.head RadixPositionPorts.Range|TokenEnd=>RadixPositionPorts.head(RadixPositionPorts.End RadixPositionPorts.Dir)
 |TokenBit b=>RadixPositionPorts.head(RadixPositionPorts.Bit RadixPositionPorts.Dir b)|WordNil=>RadixPositionPorts.head RadixPositionPorts.SrcNil|WordCons=>RadixDepthHost.Base(RadixJointNameHost.src RadixDepthHost.I.Cons)end.
Definition from_old z:=match z with RadixPositionPorts.End RadixPositionPorts.Span=>Some AbsoluteEnd|RadixPositionPorts.Bit RadixPositionPorts.Span b=>Some(AbsoluteBit b)
 |RadixPositionPorts.Nil=>Some EmptyList|RadixPositionPorts.Cons=>Some IDCell|RadixPositionPorts.Range=>Some SpanCell|RadixPositionPorts.End RadixPositionPorts.Dir=>Some TokenEnd|RadixPositionPorts.Bit RadixPositionPorts.Dir b=>Some(TokenBit b)|RadixPositionPorts.SrcNil=>Some WordNil|_=>None end.
Definition old_view x:=match RadixPositionPorts.view x with Some z=>from_old z|None=>match x with RadixDepthHost.Base(RadixJointNameHost.Input q)=>match RadixJointNameHost.decode q with Some RadixDepthHost.I.Cons=>Some WordCons|_=>None end|_=>None end end.
Lemma old_reflect z:old_view(old_head z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma old_exact x z:old_view x=Some z->old_head z=x.
Proof. unfold old_view;destruct(RadixPositionPorts.view x)as[s|]eqn:E.
 - rewrite <-(RadixPositionPorts.faithful _ E);destruct s;try destruct k;try discriminate;intros P;now injection P as <-.
 - destruct x as[[q|q|q]|q|];try discriminate;destruct(RadixJointNameHost.decode q)as[s|]eqn:F;try discriminate;
   destruct s;try discriminate;intros P;injection P as <-;unfold old_head;now rewrite(RadixJointNameHost.faithful _ F).
Qed.
Definition row_head z:=match z with AbsoluteEnd=>RadixSliceRows.K RadixSliceMath.End|AbsoluteBit b=>RadixSliceRows.K(RadixSliceMath.Bit b)
 |EmptyList=>RadixSliceRows.C RadixSliceRows.Nil|IDCell=>RadixSliceRows.C RadixSliceRows.IDs|SpanCell=>RadixSliceRows.C RadixSliceRows.Ranges|TokenEnd=>RadixSliceRows.C RadixSliceRows.TokenEnd
 |TokenBit b=>RadixSliceRows.C(RadixSliceRows.TokenBit b)|WordNil=>RadixSliceRows.C RadixSliceRows.TokenNil|WordCons=>RadixSliceRows.C RadixSliceRows.Tokens end.
Definition shared x:=match x with RadixSliceRows.K RadixSliceMath.End=>Some AbsoluteEnd|RadixSliceRows.K(RadixSliceMath.Bit b)=>Some(AbsoluteBit b)
 |RadixSliceRows.C RadixSliceRows.Nil=>Some EmptyList|RadixSliceRows.C RadixSliceRows.IDs=>Some IDCell|RadixSliceRows.C RadixSliceRows.Ranges=>Some SpanCell|RadixSliceRows.C RadixSliceRows.TokenEnd=>Some TokenEnd
 |RadixSliceRows.C(RadixSliceRows.TokenBit b)=>Some(TokenBit b)|RadixSliceRows.C RadixSliceRows.TokenNil=>Some WordNil|RadixSliceRows.C RadixSliceRows.Tokens=>Some WordCons|_=>None end.
Lemma shared_head z:shared(row_head z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma shared_exact x z:shared x=Some z->row_head z=x. Proof. destruct x as[x|x];destruct x;try discriminate;intro E;now injection E as <-. Qed.
Inductive cmd:Set:=Copies|Back(b:bool)|Triple|Boot|Stored|Keep.
Inductive label:Set:=Old(s:RadixPositionPorts.label)|Rows(s:RadixSliceRows.label)|C(s:cmd).
Definition inst s:=match shared s with Some z=>Old(RadixPositionPorts.Old(old_head z))|None=>Rows s end.
Definition decode s:=match s with Old(RadixPositionPorts.Old x)=>option_map row_head(old_view x)|Rows x=>match shared x with None=>Some x|_=>None end|_=>None end.
Lemma reflect x:decode(inst x)=Some x.
Proof. unfold inst;destruct(shared x)as[z|]eqn:E;[cbn[decode];rewrite old_reflect;change(Some(row_head z)=Some x);now rewrite(shared_exact _ E)|cbn[decode];now rewrite E]. Qed.
Lemma exact_label s x:decode s=Some x->inst x=s.
Proof. destruct s as[[s|s|s]|s|s];try discriminate.
 - unfold decode;destruct(old_view s)as[z|]eqn:E;try discriminate;intros F;injection F as <-;unfold inst;now rewrite shared_head,(old_exact _ E).
 - unfold decode;destruct(shared s)eqn:E;try discriminate;intros F;injection F as <-;unfold inst;now rewrite E. Qed.
Definition pos k:=match k with Old s=>RadixPositionPorts.pos s|Rows s=>RadixSliceRows.pos s|C Triple|C Stored=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixPositionPorts.aux s|Rows s=>RadixSliceRows.aux s|C Copies|C(Back _)=>1|C Triple=>3|C Boot=>4|C Stored=>10|C Keep=>2 end.
Lemma polarity x:pos(inst x)=RadixSliceRows.pos x. Proof. destruct x as[x|x];destruct x;reflexivity. Qed.
Lemma arity x:aux(inst x)=RadixSliceRows.aux x. Proof. destruct x as[x|x];destruct x;reflexivity. Qed.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition r {A:Set} s(xs:list(term label A)):=node(inst s)xs.
Definition data {A:Set} z(xs:list(term label A)):=r(row_head z)xs.
Definition padding {A:Set}:term label A:=data(AbsoluteBit false)[data(AbsoluteBit false)[data AbsoluteEnd[]]].
Definition bridge:=equation(v 12)(c Copies[c Boot[v 3;v 4;v 6;c Stored[v 0;v 1;v 2;v 5;v 7;v 8;v 9;v 10;v 11;v 13]]]).
Definition ext p n:option(graph label nat):=match p,n with RadixPositionPorts.C RadixPositionPorts.DirBuilt,RadixPositionPorts.C RadixPositionPorts.Saved=>Some bridge|_,_=>None end.
Definition drow p n:option(graph label nat):=match p,n with
 |TokenEnd,Copies=>Some(equation(c Triple[data TokenEnd[];padding;padding])(v 0))
 |TokenBit b,Copies=>Some(equation(v 0)(c Copies[c(Back b)[v 1]]))
 |_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Triple,Back b=>Some(equation(c Triple[data(TokenBit b)[v 0];data(AbsoluteBit b)[v 1];data(AbsoluteBit b)[v 2]])(v 3))
 |Triple,Boot=>Some(equation(v 3)(r(RadixSliceRows.C RadixSliceRows.Walk)[v 4;v 5;v 1;v 2;r(RadixSliceRows.C RadixSliceRows.Empty)[];r(RadixSliceRows.C RadixSliceRows.Empty)[];data WordNil[];c Keep[v 0;v 6]]))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match n with
 |Old y=>match p with Old x=>match RadixPositionPorts.table x y with Some g=>Some(place Old g)|None=>ext x y end|_=>None end
 |Rows y=>match shared y,decode p with None,Some x=>option_map(place inst)(RadixSliceRows.table x y)|_,_=>None end
 |C y=>match p with Old(RadixPositionPorts.Old x)=>match old_view x with Some z=>drow z y|_=>None end|C x=>own x y|_=>None end end.
Lemma front_hit p n g:RadixPositionPorts.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. intro E;unfold table;now rewrite E. Qed.
Lemma row_hit p n g:RadixSliceRows.table p n=Some g->table(inst p)(inst n)=Some(place inst g).
Proof. intro E;assert(N:shared n=None).
 { destruct(shared n)as[z|]eqn:F;auto;pose proof(@RadixSliceRows.signature p n g E)as[_[Neg _]];rewrite <-(shared_exact _ F)in Neg;destruct z;discriminate. }
 unfold inst at 2;rewrite N;cbn[table];rewrite N,reflect,E;reflexivity. Qed.
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Ltac local_ok:=let hit:=fresh "hit" in intro hit;injection hit as <-;split;[reflexivity|];split;[reflexivity|];split;[apply conservation;reflexivity|];split;[apply internal_ok;reflexivity|];split;[reflexivity|cbn;lia].
Lemma ext_valid p n g:ext p n=Some g->valid(Old p)(Old n)g.
Proof. destruct p as[p|p|p],n as[n|n|n];try discriminate;destruct p,n;try discriminate;local_ok. Qed.
Lemma drow_valid p n g:drow p n=Some g->valid(Old(RadixPositionPorts.Old(old_head p)))(C n)g.
Proof. destruct p,n;try discriminate;local_ok. Qed.
Lemma own_valid p n g:own p n=Some g->valid(C p)(C n)g.
Proof. destruct p,n;try discriminate;local_ok. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;destruct n as[n|n|n].
 - destruct p as[p|p|p];try discriminate;unfold table in E;destruct(RadixPositionPorts.table p n)as[z|]eqn:F;
   [injection E as <-;exact(@embedded _ _ Old RadixPositionPorts.pos pos RadixPositionPorts.aux aux RadixPositionPorts.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixPositionPorts.signature F)|apply ext_valid,E].
 - unfold table in E;destruct(shared n)eqn:N;try discriminate;destruct(decode p)as[x|]eqn:P;try discriminate;
   destruct(RadixSliceRows.table x n)as[z|]eqn:F;try discriminate;injection E as <-;rewrite <-(exact_label _ P).
   assert(Y:inst n=Rows n)by(unfold inst;rewrite N;reflexivity);rewrite <-Y.
   destruct(@embedded _ _ inst RadixSliceRows.pos pos RadixSliceRows.aux aux RadixSliceRows.table 8 x n z polarity arity RadixSliceRows.signature F)as[L[R0[T[B[A M0]]]]];repeat split;try assumption;lia.
 - destruct p as[[p|p|p]|p|p];try discriminate;[unfold table in E;destruct(old_view p)as[z|]eqn:P;try discriminate;rewrite <-(old_exact _ P);apply drow_valid,E|apply own_valid,E].
Qed.
Print Assumptions signature.

Lemma transfer {S A B:Set}(j:S->label)(f:A->term label B)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g d v h,RadixBackendWire.path a t g d v h->RadixBackendWire.path pos table(graft j f g)d v(graft j f h).
Proof. intros Pol Hit g d v h Run;induction Run;[constructor|];eapply RadixBackendWire.step;[|exact IHRun];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pol Hit A B f _ _ _ H). Qed.
