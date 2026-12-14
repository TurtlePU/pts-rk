From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortInjection RAMPortGraft PRAMPortSignature RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixInternPorts RadixInternKeys RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixInternPorts.
Module W:=RadixBackendWire.
(** Reverse preorder visits the right and left children before their parent.
    The pending stack therefore holds the left identifier above the right
    identifier. A second list receives one computed identifier per site. *)
Inductive control:Set:=Nil|Cell(bin:bool)|Cons|Scan|Pull|Second|Dup1|Dup2|Concat|Joined|ConsBack(b:bool)
 |Prepend(bin:bool)|Enter(bin:bool)|Yield|Seal|Bank.
Inductive label:Set:=K(s:P.label)|C(c:control).
Definition pos k:=match k with K s=>P.pos s|C Nil|C(Cell _)|C Cons|C Joined|C Bank=>true|_=>false end.
Definition aux k:=match k with K s=>P.aux s|C Nil=>0|C(Cell _)|C Bank=>3|C Cons|C Concat=>2
 |C Joined|C(ConsBack _)=>1|C Scan|C Yield=>4|C(Prepend _)=>4|C(Enter _)=>3|C Seal=>5|C Second|C Dup2=>7|_=>6 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K s)xs.
Definition v:=@var label nat.
Definition scan {A:Set}(xs t stk acc o:term label A):=equation xs(c Scan[t;stk;acc;o]).
Definition cat {A:Set}(a b o:term label A):=equation a(c Concat[b;o]).
Definition pack {A:Set} bin(op l r t site tail stk acc o:term label A):=
 cat l r(c(Prepend bin)[op;t;site;c Yield[tail;stk;acc;o]]).
Definition table(p n:label):option(graph label nat):=match p,n with
 |K s,K z=>option_map(place K)(P.table s z)
 |C Nil,C Scan=>Some(equation(c Bank[v 0;v 1;v 2])(v 3))
 |C(Cell false),C Scan=>Some(equation(v 0)(k P.Copy[c Dup1[v 1;v 2;v 3;v 4;v 5;v 6]]))
 |K P.Twins,C Dup1=>Some(equation(v 0)(k P.Copy[c Dup2[v 1;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |K P.Twins,C Dup2=>Some(pack false(v 2)(v 0)(v 1)(v 5)(v 3)(v 4)(v 6)(v 7)(v 8))
 |C(Cell true),C Scan=>Some(equation(v 4)(c Pull[v 0;v 1;v 2;v 3;v 5;v 6]))
 |C Cons,C Pull=>Some(equation(v 1)(c Second[v 2;v 0;v 3;v 4;v 5;v 6;v 7]))
 |C Cons,C Second=>Some(pack true(v 2)(v 3)(v 0)(v 6)(v 4)(v 5)(v 1)(v 7)(v 8))
 |K P.End,C Concat=>Some(equation(c Joined[v 0])(v 1))
 |K(P.Bit b),C Concat=>Some(cat(v 0)(v 1)(c(ConsBack b)[v 2]))
 |C Joined,C(ConsBack b)=>Some(equation(c Joined[k(P.Bit b)[v 0]])(v 1))
 |C Joined,C(Prepend bin)=>Some(cat(v 1)(v 0)(c(Enter bin)[v 2;v 3;v 4]))
 |C Joined,C(Enter bin)=>Some(equation(v 1)(k P.Intern[k(P.Bit bin)[v 0];v 2;v 3]))
 |K P.Reply,C Yield=>Some(equation(v 1)(k P.Copy[c Seal[v 0;v 2;v 3;v 4;v 5]]))
 |K P.Twins,C Seal=>Some(scan(v 3)(v 2)(c Cons[v 0;v 4])(c Cons[v 1;v 5])(v 6))
 |_,_=>None end.
Definition inherited p n:table(K p)(K n)=option_map(place K)(P.table p n).
Proof. destruct p;reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?6)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros p n g E;pose proof(local p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in E;destruct(P.table p n)as[z|]eqn:R;try discriminate;inversion E;subst.
   destruct(embedded K P.pos pos P.aux aux P.table 5 p n z (fun _=>eq_refl)(fun _=>eq_refl)P.signature R)as[L [M [V [Z [A B]]]]];repeat split;auto;lia. }
 all:cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P0 N] F] B] G] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {A:Set} bs:=rename K(@P.word A bs).
Definition store {A:Set} t:=rename K(@P.store A t).
Record input:=Token { fork:bool; op:list bool; site:list bool }.
Fixpoint stream {A:Set}(xs:list input):term label A:=match xs with []=>c Nil[]|z::zs=>c(Cell(fork z))[word(op z);word(site z);stream zs]end.
Fixpoint words {A:Set}(xs:list(list bool)):term label A:=match xs with []=>c Nil[]|z::zs=>c Cons[word z;words zs]end.
Lemma sub_word {A B:Set} bs(f:A->term label B):sub_term f(@word A bs)=word bs.
Proof. induction bs;[reflexivity|change(k(P.Bit a)[sub_term f(word bs)]=k(P.Bit a)[word bs]);now rewrite IHbs]. Qed.
Lemma sub_store {A B:Set} t(f:A->term label B):sub_term f(@store A t)=store t.
Proof. induction t as[|v|t1 IHt1 t2 IHt2];[reflexivity|change(k P.Tip[sub_term f(word(P.id_of v))]=k P.Tip[word(P.id_of v)]);now rewrite sub_word|change(k P.Branch[sub_term f(store t1);sub_term f(store t2)]=k P.Branch[store t1;store t2]);now rewrite IHt1,IHt2]. Qed.
Lemma sub_rename_word {A B:Set} bs(f:A->term label B):sub_term f(rename K(@P.word A bs))=word bs.
Proof. apply sub_word. Qed.
Lemma sub_rename_store {A B:Set} t(f:A->term label B):sub_term f(rename K(@P.store A t))=store t.
Proof. apply sub_store. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma clone {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(k P.Copy[o]))(1+2*length bs)(1+2*length bs)
 (equation(k P.Twins[word bs;word bs])o).
Proof. pose proof(@P.copy unit bs(var tt))as Q;pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)P.pos pos P.table table(fun _=>eq_refl)inherited _ _ _ _ Q)as G.
 cbn[graft place P.twinned rename sub_graph sub_term map]in G;now rewrite !sub_rename_word in G. Qed.
Lemma intern {A:Set} key site t(o:term label A):RadixRAMTrie.fits(length key)t->exists d,W.path pos table
 (equation(store t)(k P.Intern[word key;word site;o]))d d(equation(k P.Reply[store(P.update key site t);word(P.assigned key site t)])o) /\
 d<=3*length key+length site+2*length(P.assigned key site t)+6.
Proof. intro Fit;destruct(@P.intern unit key site t Fit(var tt))as[d[Path D]];exists d;split;[|exact D].
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)P.pos pos P.table table(fun _=>eq_refl)inherited _ _ _ _ Path)as G.
 cbn[graft place P.enter P.returned rename sub_graph sub_term map]in G;now rewrite !sub_rename_word,!sub_rename_store in G. Qed.
Lemma concat {A:Set} x y(o:term label A):W.path pos table(cat(word x)(word y)o)(1+2*length x)(1+2*length x)(equation(c Joined[word(x++y)])o).
Proof. revert o;induction x as [|b x IH];intro o;[fire|].
 replace (1+2*length(b::x))with(1+((1+2*length x)+1))by(cbn;lia).
 step1;eapply W.link;[apply IH|fire]. Qed.
Definition controls:=[Nil;Cell false;Cell true;Cons;Scan;Pull;Second;Dup1;Dup2;Concat;Joined;ConsBack false;ConsBack true;
 Prepend false;Prepend true;Enter false;Enter true;Yield;Seal;Bank].
Lemma alphabet s:In s(map K P.labels++map C controls).
Proof. destruct s as[s|c];apply in_or_app;[left;apply in_map,P.finite|right;apply in_map];destruct c;try destruct bin;try destruct b;cbn;tauto. Qed.
Definition key bin op l r:=(bin:bool)::(op++l++r).
Definition prepare {A:Set} bin op l r t site(o:term label A):=cat(word l)(word r)(c(Prepend bin)[word op;store t;word site;o]).
Theorem prepared {A:Set} bin op l r t site(o:term label A):let h:=key bin op l r in RadixRAMTrie.fits(length h)t->
 exists d,W.path pos table(prepare bin op l r t site o)d d
 (equation(k P.Reply[store(P.update h site t);word(P.assigned h site t)])o) /\
 d<=2*length l+2*length op+3*length h+length site+2*length(P.assigned h site t)+10.
Proof. intros h Fit;destruct(@intern A h site t o Fit)as[d[Run C0]].
 exists((1+2*length l)+(1+((1+2*length op)+(1+d))));split;[|lia].
 eapply W.link;[apply concat|];step1;eapply W.link;[apply concat|];step1;exact Run. Qed.
Definition stash {A:Set} t id xs stk acc(o:term label A):=equation(k P.Reply[store t;word id])(c Yield[stream xs;words stk;words acc;o]).
Lemma collect {A:Set} t id xs stk acc(o:term label A):W.path pos table(stash t id xs stk acc o)
 (1+((1+2*length id)+1))(1+((1+2*length id)+1))(scan(stream xs)(store t)(words(id::stk))(words(id::acc))o).
Proof. step1;eapply W.link;[apply clone|fire]. Qed.
Lemma atom {A:Set} op site xs t stk acc(o:term label A):let h:=key false op op op in RadixRAMTrie.fits(length h)t->
 let id:=P.assigned h site t in exists d,W.path pos table(scan(stream(Token false op site::xs))(store t)(words stk)(words acc)o)d d
 (scan(stream xs)(store(P.update h site t))(words(id::stk))(words(id::acc))o)/\
 d<=8*length op+3*length h+length site+4*length id+20.
Proof. intros h Good id;set(fin:=c Yield[stream xs;words stk;words acc;o]).
 destruct(@prepared A false op op op t site fin Good)as[d[Run D]];fold h id in D.
 eexists;split.
 - step1;eapply W.link;[apply clone|];step1;eapply W.link;[apply clone|];step1;eapply W.link;[exact Run|apply collect].
 - cbn [RadixInternScan.op];lia.
Qed.
Lemma binary {A:Set} op site xs t l r stk acc(o:term label A):let h:=key true op l r in RadixRAMTrie.fits(length h)t->
 let id:=P.assigned h site t in exists d,W.path pos table(scan(stream(Token true op site::xs))(store t)(words(l::r::stk))(words acc)o)d d
 (scan(stream xs)(store(P.update h site t))(words(id::stk))(words(id::acc))o)/\
 d<=2*length l+2*length op+3*length h+length site+4*length id+20.
Proof. intros h Good id;set(fin:=c Yield[stream xs;words stk;words acc;o]).
 destruct(@prepared A true op l r t site fin Good)as[d[Run D]];fold h id in D.
 eexists;split;[step1;step1;step1;eapply W.link;[exact Run|apply collect]|cbn [RadixInternScan.op];lia].
Qed.
Print Assumptions atom.
Print Assumptions binary.
Print Assumptions signature.
