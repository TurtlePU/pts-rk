From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec CompactRecords ClosedTarget RAMInput RAMLayout RAMDeclarations RAMFileLayout RAMFrameLanes RAMPlacement CompactScope CompactMachine NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolHeadRules RadixPoolHeadSteps.
From PTSrk.ExplicitPTS.research Require RadixPoolHeadFacts RadixRAMPaths RadixRAMChild RadixRAMBuild RadixRAMStatements RadixBackendIndexed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive stage(U:Set):Set:=OuterUse(outer held:term label U)|InnerUse(p dom held:term label U).
Arguments OuterUse {_}. Arguments InnerUse {_}.
Definition wanted {U:Set}(s:stage U):=match s with OuterUse p c=>cmd Outer[p;c]|InnerUse p d c=>cmd Prior[p;d;c]end.
Definition receipt {U:Set}(s:stage U)(n:term label U):=match s with OuterUse p c=>cmd Target[n;p;c]|InnerUse p d c=>cmd Cited[n;p;d;c]end.
Lemma arrive {U:Set}(s:stage U)t n id q:W.path pos table(equation(raw(RadixRAMStatements.New RadixRAMStatements.Found)[mem t;word n;word id;word q])(wanted s))1 1
 (equation(word id)(discard(word q)(copy Addr[mem t;receipt s(word n)]))). Proof. destruct s;fire. Qed.
Lemma product_record {U:Set} w rs t n id A B(s:stage U):let xs:=map RadixBackendIndexed.decoded rs in let q:=RadixPoolHeadFacts.stmt xs(number n)(number id)in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->number id<number n->placed xs q(raw_node(ClosedTarget.node prod_tag A B))->
 exists a e d,W.path pos table(choose(mem t)(word n)(word id)(wanted s))d d(record Pi t(digits w q)a e(receipt s(word n))) /\length a=w /\length e=w /\ q<2^w /\d<=37*w+56.
Proof. intros xs q M U0 N J Less Ty;destruct(@select U w rs t n id(wanted s)M U0 N J Less)as[key[ds[Got[Len[Num C0]]]]];change(number key=q)in Num.
 destruct(@RadixRAMPaths.row_head w rs q _ U0 Ty)as[tag[a[e[At[Tag[La Le]]]]]];assert(Kind:classify tag=Pi)by(apply(kind_pi tag a);exact Tag).
 destruct(@inspect_row U w rs t key tag a e(receipt s(word n))M U0 Len ltac:(now rewrite Num))as[di[Read C1]];rewrite Kind in Read.
 assert(E:key=digits w q)by(rewrite <-Num;apply canon,Len).
 assert(Under:q<2^w)by(rewrite <-Num,<-Len;apply word_range).
 exists a,e,(ds+(1+(((1+length id)+1)+di)));split;[eapply W.link;[exact Got|];eapply W.link;[apply arrive|];eapply W.link;[apply dispose|];now rewrite <-E|lia]. Qed.
Definition origin {U:Set} t n id p (held:term label U):=choose(mem t)(word n)(word id)(wanted(OuterUse(word p)held)).
Definition branch {U:Set} t n p dom k a e(held:term label U):=record k t p a e(cmd Branch[word n;word dom;held]).
Lemma at_bound xs p x n:placed xs p x->length xs<2^n->S p<2^n.
Proof. intros Pl Bound;pose proof(located_size _ _ _ Pl);pose proof(nonempty_size x);lia. Qed.
Theorem head {U:Set} w rs t n id p ic A B (held:term label U):let xs:=map RadixBackendIndexed.decoded rs in let q:=RadixPoolHeadFacts.stmt xs(number n)(number id) in let site:=child xs(number p)0 in let dom:=child xs q 0 in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs<2^w->length n=w->length id=w->length p=w->number id<number n->placed xs q(raw_node(ClosedTarget.node prod_tag A B))->placed xs(number p)(proof_node(use_code(number id)ic))->
 exists tag a e d,RadixBackendScope.scope_tag(tag,a)=top(proof_node ic) /\length a=w /\length e=w /\
 W.path pos table(origin t n id p held)d d(branch t n(digits w site)(digits w dom)(classify tag)a e held) /\d<=52*w+85.
Proof. intros xs q site dom M U0 Fit LenN LenI LenP Less PI Pl;assert(Bound:length xs<2^w)by(unfold xs;now rewrite length_map).
 destruct(@product_record U w rs t n id A B(OuterUse(word p)held)M U0 LenN LenI Less PI)as[a[e[d[Grab[La[Le[Q C0]]]]]]];fold xs q in Grab,Q.
 assert(Dq:number(digits w q)=q)by(apply digits_number,Q).
 destruct(@children U w rs t q(digits w q)0(cmd Dom[word n;word p;held])M U0(digits_length _ _)Dq(@at_bound _ _ _ _ PI Bound))as[y[dy[Dom0[Ly[Ny C1]]]]];change(number y=dom)in Ny.
 destruct(@children U w rs t(number p)p 0(cmd Inner[word n;word y;held])M U0 LenP eq_refl(@at_bound _ _ _ _ Pl Bound))as[z[dz[Child[Zy[Nz C2]]]]];change(number z=site)in Nz.
 assert(InnerAt:placed xs site(proof_node ic))by(eapply(@located_child _ _ _ 0 _ Pl);reflexivity).
 destruct(@RadixRAMPaths.row_head w rs site _ U0 InnerAt)as[tag[b[f[At[Tag[Lb Lf]]]]]].
 destruct(@inspect_row U w rs t z tag b f(cmd Branch[word n;word y;held])M U0 Zy ltac:(now rewrite Nz))as[di[Read C3]].
 assert(Y:y=digits w dom)by(rewrite <-Ny;apply canon,Ly);assert(Z:z=digits w site)by(rewrite <-Nz;apply canon,Zy).
 exists tag,b,f,(d+(1+(((1+length a)+1)+(((1+length e)+1)+(dy+(1+(dz+(1+di))))))));split;[exact Tag|];split;[exact Lb|];split;[exact Lf|];split.
 - eapply W.link;[exact Grab|];step1;eapply W.link;[apply dispose|];eapply W.link;[apply dispose|];eapply W.link;[exact Dom0|];step1;eapply W.link;[exact Child|];step1;unfold branch;now rewrite <-Y,<-Z.
 - cbn [Nat.mul]in C1,C2;lia. Qed.
Definition ready {U:Set} t n b q r(held:term label U):=equation held(cmd Dispatch[mem t;word n;word b;word q;word r]).
Lemma inline {U:Set} w rs t n p dom a e(held:term label U):let xs:=map RadixBackendIndexed.decoded rs in let b:=child xs(number p)1 in let r:=child xs(number p)3 in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length p=w->S(number p)<2^w->length a=w->length e=w->
 exists d,W.path pos table(branch t n p dom App a e held)d d(ready t n(digits w b)dom(digits w r)held)/\d<=39*w+65.
Proof. intros xs b r M U0 Pp Lim A E;destruct(@children U w rs t(number p)p 1(cmd Fun[word n;word dom;held])M U0 Pp eq_refl Lim)as[y[h[Child[Len[Num C]]]]];change(number y=b)in Num.
 destruct(@ends2 U w rs t y(cmd InlineArg[word y;word n;word dom;held])M U0 Len)as[z[d[Arg[Z[Val C0]]]]];change(number z=ends xs(ends xs(number y)))in Val;rewrite Num in Val;change(number z=r)in Val.
 assert(Y:y=digits w b)by(rewrite <-Num;apply canon,Len);assert(V:z=digits w r)by(rewrite <-Val;apply canon,Z).
 exists(1+(((1+length a)+1)+(((1+length e)+1)+(h+(1+((1+2*length y)+(1+(d+1))))))));split.
 - step1;eapply W.link;[apply dispose|];eapply W.link;[apply dispose|];eapply W.link;[exact Child|];step1;eapply W.link;[apply duplicate|];step1;eapply W.link;[exact Arg|];rewrite <-Y,<-V;fire.
 - cbn [Nat.mul]in C,C0;lia. Qed.
Lemma shared {U:Set} w rs t n p dom id e A B(held:term label U):let xs:=map RadixBackendIndexed.decoded rs in let q:=RadixPoolHeadFacts.stmt xs(number n)(number id)in
 let b:=child xs q 1 in let r:=child xs(number p)0 in RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs<2^w->
 length p=w->S(number p)<2^w->length n=w->length id=w->length e=w->number id<number n->placed xs q(raw_node(ClosedTarget.node prod_tag A B))->
 exists d,W.path pos table(branch t n p dom Use id e held)d d(ready t n(digits w b)dom(digits w r)held)/\d<=55*w+92.
Proof. intros xs q b r M U0 Fit L Lim N J E Less Ty;assert(Bound:length xs<2^w)by(unfold xs;now rewrite length_map).
 destruct(@product_record U w rs t n id A B(InnerUse(word p)(word dom)held)M U0 N J Less Ty)as[a[f[df[Pick[La[Lf[Q C]]]]]]];fold xs q in Pick,Q.
 destruct(@children U w rs t q(digits w q)1(cmd Body[word n;word p;word dom;held])M U0(digits_length _ _)(@digits_number w q Q)(@at_bound _ _ _ _ Ty Bound))as[y[h[Body0[Len[Num C0]]]]];change(number y=b)in Num.
 destruct(@children U w rs t(number p)p 0(cmd InlineArg[word y;word n;word dom;held])M U0 L eq_refl Lim)as[z[d[Arg[Z[Val C1]]]]];change(number z=r)in Val.
 assert(Y:y=digits w b)by(rewrite <-Num;apply canon,Len);assert(V:z=digits w r)by(rewrite <-Val;apply canon,Z).
 exists(1+(((1+length e)+1)+(df+(1+(((1+length a)+1)+(((1+length f)+1)+(h+(1+(d+1)))))))));split.
 - step1;eapply W.link;[apply dispose|];eapply W.link;[exact Pick|];step1;eapply W.link;[apply dispose|];eapply W.link;[apply dispose|];eapply W.link;[exact Body0|];step1;eapply W.link;[exact Arg|];rewrite <-Y,<-V;fire.
 - cbn[Nat.mul]in C0,C1;lia. Qed.
Print Assumptions head.
Print Assumptions inline.
Print Assumptions shared.
