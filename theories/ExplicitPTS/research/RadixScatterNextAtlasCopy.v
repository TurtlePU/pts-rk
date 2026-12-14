From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal SparseViewNames RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixOpenPorts RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive form:Set:=Word(bs:bytes)|Pair(single:bool)(l r:form).
Inductive request:Set:=Clone(t:form)|Read(rem acc:bytes)|Write(rem acc:bytes).
Definition action_on q:action request bool form:=match q with
 |Clone(Word [])=>Emit(Word[])|Clone(Word(b::bs))=>Again(Read bs[b])|Clone(Pair k l r)=>ForkJobs k(Clone l)(Clone r)
 |Read [] acc=>Again(Write acc [])|Read(b::bs)acc=>Again(Read bs(b::acc))
 |Write [] acc=>Emit(Word acc)|Write(b::bs)acc=>Again(Write bs(b::acc))end.
Definition merge k l r:=Pair k l r.
Fixpoint fee t:=match t with Word bs=>if bs then 1 else 2*length bs+2|Pair _ l r=>fee l+fee r+3 end.
Fixpoint depth t:=match t with Word bs=>if bs then 1 else 2*length bs+2|Pair _ l r=>Nat.max(depth l)(depth r)+3 end.
Local Abbreviation runs:=(finishes action_on merge).
Lemma write_run bs:forall acc,runs(Job(Write bs acc))(S(length bs))(S(length bs))(Word(rev bs++acc)).
Proof. induction bs;intro;[apply emit_run;reflexivity|cbn[length rev];rewrite <-app_assoc;apply again_run with(u:=Write bs(a::acc));[reflexivity|apply IHbs]]. Qed.
Lemma read_run bs:forall acc,runs(Job(Read bs acc))(2*length bs+length acc+2)(2*length bs+length acc+2)(Word(rev acc++bs)).
Proof. induction bs;intro acc.
 - rewrite Nat.mul_0_r;rewrite app_nil_r;pose proof(write_run acc [])as W;rewrite app_nil_r in W;replace(0+length acc+2)with(S(S(length acc)))by lia;apply again_run with(u:=Write acc []);[reflexivity|exact W].
 - cbn [length];replace(2*S(length bs)+length acc+2)with(S(2*length bs+S(length acc)+2))by lia;apply again_run with(u:=Read bs(a::acc));[reflexivity|];pose proof(IHbs(a::acc))as H;cbn [length rev]in H;now rewrite <-app_assoc in H. Qed.
Theorem copy_cost t:exists d,runs(Job(Clone t))d(fee t)t /\d<=depth t.
Proof. induction t as[bs|k l [dl[L Dl]]r[dr[R Dr]]].
 - destruct bs as[|b bs];[exists 1;split;[apply emit_run;reflexivity|reflexivity]|].
   exists(2*S(length bs)+2);split;[|reflexivity];cbn [fee length];
   replace(2*S(length bs)+2)with(S(2*length bs+length[b]+2))by(cbn[length];lia);apply again_run with(u:=Read bs[b]);[reflexivity|apply read_run].
 - destruct(@fork_run _ _ _ action_on merge (Clone(Pair k l r))k(Clone l)(Clone r)dl(fee l)dr(fee r)l r eq_refl L R)as[d[C D]];
   exists d;split;[cbn[fee];replace(fee l+fee r+3)with(1+(fee l+fee r+2))by lia;exact C|cbn[depth];lia]. Qed.
Inductive cmd:Set:=Copy|Drain|Restore|Doubled|First(single:bool)|Second(single:bool).
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Ctl(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Ctl Doubled=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Ctl Copy=>1|Ctl Drain|Ctl Doubled|Ctl(First _)=>2|_=>3 end.
Definition c {A:Set}s(ws:list(term symbol A)):=node(Ctl s)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition pair_label (s:bool):=Sort(if s then RadixPorts.Single else RadixPorts.Branch).
Definition pair {A:Set}s(l r:term symbol A):=node(pair_label s)[l;r].
Definition v:=@var symbol nat.
Definition fork_row k:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in fresh(beside
 (equation(a 0)(c Copy[c(First k)[var None;a 2]]))(equation(a 1)(c Copy[var None]))).
Definition table p n:option(graph symbol nat):=match p,n with
 |Sort RadixPorts.EndKey,Ctl Copy=>Some(equation(c Doubled[z;z])(v 0))
 |Sort(RadixPorts.Digit b),Ctl Copy=>Some(equation(v 0)(c Drain[bit b z;v 1]))
 |Sort RadixPorts.Single,Ctl Copy=>Some(fork_row true)|Sort RadixPorts.Branch,Ctl Copy=>Some(fork_row false)
 |Sort(RadixPorts.Digit b),Ctl Drain=>Some(equation(v 0)(c Drain[bit b(v 1);v 2]))
 |Sort RadixPorts.EndKey,Ctl Drain=>Some(equation(v 0)(c Restore[z;z;v 1]))
 |Sort(RadixPorts.Digit b),Ctl Restore=>Some(equation(v 0)(c Restore[bit b(v 1);bit b(v 2);v 3]))
 |Sort RadixPorts.EndKey,Ctl Restore=>Some(equation(c Doubled[v 0;v 1])(v 2))
 |Ctl Doubled,Ctl(First k)=>Some(equation(v 2)(c(Second k)[v 0;v 1;v 3]))
 |Ctl Doubled,Ctl(Second k)=>Some(equation(c Doubled[pair k(v 2)(v 0);pair k(v 3)(v 1)])(v 4))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?6)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as[s|p],n as[t|n];try destruct s;try destruct t;try destruct p;try destruct n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 6.
Proof. intros p n rhs T;pose proof(all_rows p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[P N] F] B] A] Size];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint wl(bs:bytes):RadixReplyTraversal.literal symbol:=match bs with []=>Atom(Sort RadixPorts.EndKey)[]|b::tl=>Atom(Sort(RadixPorts.Digit b))[wl tl]end.
Fixpoint data t:=match t with Word bs=>wl bs|Pair k l r=>Atom(pair_label k)[data l;data r]end.
Definition target q:=match q with Clone t=>data t|Read bs _|Write bs _=>wl bs end.
Definition op q:=match q with Clone _=>Form(Ctl Copy)[]|Read _ acc=>Form(Ctl Drain)[wl acc]|Write _ acc=>Form(Ctl Restore)[wl acc;wl acc]end.
Definition result t:=Atom(Ctl Doubled)[data t;data t].
Definition first k:=Form(Ctl(First k))[].
Definition second k t:=Form(Ctl(Second k))[data t;data t].
Local Abbreviation drawing:=(@draw request bool form symbol target op result first second).
Lemma raised {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entry {A:Set}q(o:term symbol A):let '(u,w):=advance action_on q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof. destruct q as[[[|b bs]|k l r]|[|b bs] acc|[|b bs] acc];try (apply edge;reflexivity).
 destruct k;apply edge;cbn [draw advance action_on target op material data agent kind stored encounter positive RadixPorts.positive pair_label table fork_row c first map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite !raised;reflexivity. Qed.
Lemma enabled q:snd(advance action_on q)=1.
Proof. destruct q as[[[]|k t u]|[] acc|[] acc];reflexivity. Qed.
Section Host.
Context {H:Set}(i:symbol->H)(pos:H->bool)(rules:H->H->option(graph@{Set Set Set Set} H nat))
 (pol:forall s,pos(i s)=positive s)(incl:forall p n g,table p n=Some g->rules(i p)(i n)=Some(place i g)).
Definition object {A:Set} t:term H A:=material(RadixOpenPorts.lit i(data t)).
Theorem duplicate {A:Set} t(o:term H A):exists d,RAMPortTrace.path pos rules(equation(object t)(node(i(Ctl Copy))[o]))d(fee t)
 (equation(node(i(Ctl Doubled))[object t;object t])o)/\d<=depth t.
Proof. destruct(copy_cost t)as[d[Run D]];exists d;split;[|exact D];exact(@RadixScatterNextOpen.installed_active _ _ i positive pos table rules pol incl _ _ _ target op result first second action_on merge enabled (@entry)
 ltac:(intros ? [] x;reflexivity) ltac:(intros ? [] l r;reflexivity) A _ _ _ _ o Run). Qed.
End Host.
Definition piece_form f (p:piece):=Pair true(Word(digits f(fst p)))(Word(digits f(snd p))).
Fixpoint view_form f(v:view):=match v with []=>Word[]|p::tl=>Pair false(piece_form f p)(view_form f tl)end.
Fixpoint atlas_form f(vs:list view):=match vs with []=>Word[]|v::tl=>Pair false(view_form f v)(atlas_form f tl)end.
Definition package f c vs ww:=Pair true(atlas_form f vs)(Pair true(Word(digits f c))(Word ww)).
Definition sort_of {H:Set}(i:symbol->H)s:=i(Sort s).
Lemma object_bit {H A:Set}(i:symbol->H)bs:@object H i A(Word bs)=rename(sort_of i)(bits bs).
Proof. induction bs;[reflexivity|change(node(i(Sort(Digit a)))[@object H i A(Word bs)]=node(i(Sort(Digit a)))[rename(sort_of i)(bits bs)]);now rewrite IHbs]. Qed.
Lemma view_rep {H A:Set}(i:symbol->H)f v:@object H i A(view_form f v)=rename(sort_of i)(view_wire f v).
Proof. induction v as[|[s n]v IH];[reflexivity|];change(node(i(Sort Branch))[node(i(Sort Single))[@object H i A(Word(digits f s));object i(Word(digits f n))];object i(view_form f v)]=
 node(i(Sort Branch))[node(i(Sort Single))[rename(sort_of i)(bits(digits f s));rename(sort_of i)(bits(digits f n))];rename(sort_of i)(view_wire f v)]);now rewrite !object_bit,IH. Qed.
Lemma atlas_rep {H A:Set}(i:symbol->H)f vs:@object H i A(atlas_form f vs)=rename(sort_of i)(atlas_wire f vs).
Proof. induction vs;[reflexivity|change(node(i(Sort Branch))[@object H i A(view_form f a);object i(atlas_form f vs)]=node(i(Sort Branch))[rename(sort_of i)(view_wire f a);rename(sort_of i)(atlas_wire f vs)]);now rewrite view_rep,IHvs]. Qed.
Lemma word_fee bs:fee(Word bs)<=2*length bs+2.
Proof. destruct bs;cbn [length fee];lia. Qed.
Lemma word_depth bs:depth(Word bs)<=2*length bs+2.
Proof. destruct bs;cbn [length depth];lia. Qed.
Lemma view_fee f v:fee(view_form f v)<=(4*f+10)*length v+1.
Proof. induction v as[|[s n]v IH];[cbn;lia|];cbn [view_form piece_form fee length fst snd];pose proof(word_fee(digits f s))as S;pose proof(word_fee(digits f n))as N;rewrite digits_length in S,N;change(fee(Word(digits f s))+fee(Word(digits f n))+3+fee(view_form f v)+3<=(4*f+10)*Datatypes.S(length v)+1);lia. Qed.
Lemma view_depth f v:depth(view_form f v)<=3*length v+2*f+5.
Proof. induction v as[|[s n]v IH];[cbn;lia|];cbn [view_form piece_form length fst snd];change(Nat.max(Nat.max(depth(Word(digits f s)))(depth(Word(digits f n)))+3)(depth(view_form f v))+3<=3*S(length v)+2*f+5).
 pose proof(word_depth(digits f s))as S;pose proof(word_depth(digits f n))as N;rewrite digits_length in S,N;lia. Qed.
Lemma atlas_fee f vs:fee(atlas_form f vs)<=(4*f+10)*piece_count vs+4*length vs+1.
Proof. unfold piece_count;induction vs as[|v vs IH];[cbn;lia|];cbn [atlas_form fee map length fold_right];pose proof(view_fee f v);nia. Qed.
Lemma atlas_depth f vs:depth(atlas_form f vs)<=3*(length vs+piece_count vs)+2*f+5.
Proof. unfold piece_count;induction vs as[|v vs IH];[cbn;lia|];cbn [atlas_form depth map length fold_right];pose proof(view_depth f v);lia. Qed.
Theorem package_fee f c vs ww:fee(package f c vs ww)<=(4*f+10)*piece_count vs+4*length vs+2*f+2*length ww+11.
Proof. unfold package;change(fee(atlas_form f vs)+(fee(Word(digits f c))+fee(Word ww)+3)+3<=(4*f+10)*piece_count vs+4*length vs+2*f+2*length ww+11);pose proof(atlas_fee f vs);pose proof(word_fee(digits f c))as C;rewrite digits_length in C;pose proof(word_fee ww);lia. Qed.
Theorem package_depth f c vs ww:depth(package f c vs ww)<=3*(length vs+piece_count vs)+2*f+2*length ww+11.
Proof. unfold package;change(Nat.max(depth(atlas_form f vs))(Nat.max(depth(Word(digits f c)))(depth(Word ww))+3)+3<=3*(length vs+piece_count vs)+2*f+2*length ww+11);pose proof(atlas_depth f vs);pose proof(word_depth(digits f c))as C;rewrite digits_length in C;pose proof(word_depth ww);lia. Qed.
Print Assumptions duplicate.
Print Assumptions package_fee.
Print Assumptions package_depth.
