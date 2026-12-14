From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactRecords CompactMachine Framing RAMInput RecordCodec RAMFrameLanes RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixBackendRecord RadixBackendFrame RadixBackendScope RadixBackendSyntax RadixOperands AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixBackendRecord.
Module F:=RadixBackendFrame.
Module S:=RadixBackendScope.
Module T:=RadixBackendSyntax.
(** The finite role attached to a child says whether it contributes a
    complete raw operand, contains proof applications, or is discarded. *)
Inductive role:Set:=File|ProofTerm|Statement|Drop|Take(mark:bool).
Definition child m (tag:Framing.tag)(slot:nat):role:=match m,tag,slot with
 |File,Framing.entry,0=>File|File,Framing.entry,1=>ProofTerm|File,Framing.entry,2=>Statement
 |Statement,rPi,0=>Take false|Statement,rPi,1=>Take true
 |ProofTerm,ePi,0|ProofTerm,ePi,1|ProofTerm,eLam,0|ProofTerm,eLam,2|ProofTerm,eApp,2|ProofTerm,eApp,3
 |ProofTerm,eCast,0|ProofTerm,eCast,1|ProofTerm,eUse _,0=>ProofTerm
 |ProofTerm,eApp,1=>Take true|_,_,_=>Drop end.
Definition ahead m:=match m with File=>true|_=>false end.
Lemma roles_equal s a m i:child m(S.scope_tag(s,a))i=child m(F.tag_of s)i.
Proof. unfold S.scope_tag;cbn [fst snd];destruct(F.tag_of s);cbn [load_arg];try destruct(NetAdd.number a=?0);
 destruct m;destruct i as [|[|[|[|i]]]];reflexivity. Qed.
Inductive ast:Set:=N0(s:R.small)(v:list bool)|N1(s:R.small)(v:list bool)(a:ast)
 |N2(s:R.small)(v:list bool)(a b:ast)|N3(s:R.small)(v:list bool)(a b c:ast)|N4(s:R.small)(v:list bool)(a b c d:ast).
Fixpoint logical(x:ast):RAMInput.node:=match x with
 |N0 s v=>RAMInput.leaf(S.scope_tag(s,v))|N1 s v a=>RAMInput.unary(S.scope_tag(s,v))(logical a)
 |N2 s v a b=>RAMInput.binary(S.scope_tag(s,v))(logical a)(logical b)
 |N3 s v a b c=>RAMInput.ternary(S.scope_tag(s,v))(logical a)(logical b)(logical c)
 |N4 s v a b c d=>RAMInput.quaternary(S.scope_tag(s,v))(logical a)(logical b)(logical c)(logical d)end.
Fixpoint drawing {A:Set}(x:ast):term T.label A:=match x with
 |N0 s v=>T.make s v T.Zero []|N1 s v a=>T.make s v T.One [drawing a]
 |N2 s v a b=>T.make s v T.Two[drawing a;drawing b]|N3 s v a b c=>T.make s v T.Three[drawing a;drawing b;drawing c]
 |N4 s v a b c d=>T.make s v T.Four[drawing a;drawing b;drawing c;drawing d]end.
Lemma layout {A:Set} x: T.represents(@drawing A x)(logical x).
Proof. induction x;cbn;constructor;auto. Qed.
Lemma complete {A:Set}(pt:term T.label A)x:T.represents pt x->exists a,pt=drawing a /\ x=logical a.
Proof.
 induction 1;repeat match goal with H:ex _|-_=>destruct H as [? [-> ->]]end;
 [eexists(N0 _ _)|eexists(N1 _ _ _)|eexists(N2 _ _ _ _)|eexists(N3 _ _ _ _ _)|eexists(N4 _ _ _ _ _ _)];split;reflexivity.
Qed.
Definition tag x:=match x with N0 s _|N1 s _ _|N2 s _ _ _|N3 s _ _ _ _|N4 s _ _ _ _ _=>F.tag_of s end.
Definition arg x:=match x with N0 _ v|N1 _ v _|N2 _ v _ _|N3 _ v _ _ _|N4 _ v _ _ _ _=>v end.
Definition direction {A}(m:role)(n:list A):=if ahead m then n else rev n.
Definition kids x:=match x with N0 _ _=>[]|N1 _ _ a=>[a]|N2 _ _ a b=>[a;b]|N3 _ _ a b c=>[a;b;c]|N4 _ _ a b c d=>[a;b;c;d] end.
Definition jobs m x:=direction m(combine (map (child m(tag x))(seq 0(length(kids x)))) (kids x)).
Definition picked:=(bool*ast)%type.
Fixpoint choose m (x:ast)(out:list picked):list picked:=
 let k:=child m(tag x) in match m with Take b=>(b,x)::out|_=>
 match x with N0 _ _=>out|N1 _ _ a=>choose(k 0)a out
 |N2 _ _ a b=>if ahead m then choose(k 1)b(choose(k 0)a out)else choose(k 0)a(choose(k 1)b out)
 |N3 _ _ a b c=>if ahead m then choose(k 2)c(choose(k 1)b(choose(k 0)a out)) else choose(k 0)a(choose(k 1)b(choose(k 2)c out))
 |N4 _ _ a b c d=>if ahead m then choose(k 3)d(choose(k 2)c(choose(k 1)b(choose(k 0)a out)))
                            else choose(k 0)a(choose(k 1)b(choose(k 2)c(choose(k 3)d out)))end end.
Lemma discard x:forall out,choose Drop x out=out.
Proof. induction x;intro out;cbn [choose child ahead];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Definition meaning(p:picked)(t:ClosedTarget.tree):=exists raw,logical(snd p)=CompactRecords.raw_node raw /\
 t=if fst p then AdaptiveMarker.mark 0 raw else AdaptiveMarker.embed raw.
Definition tag_node x:=match x with RAMInput.leaf s|RAMInput.unary s _|RAMInput.binary s _ _|RAMInput.ternary s _ _ _|RAMInput.quaternary s _ _ _ _=>s end.
Definition pointed(p:picked):=(fst p,logical(snd p)).
Fixpoint scripts m (x:RAMInput.node)(out:list (bool*RAMInput.node)):= 
 let k:=child m(tag_node x) in match m with Take b=>(b,x)::out|_=>
 match x with RAMInput.leaf _=>out|RAMInput.unary _ a=>scripts(k 0)a out
 |RAMInput.binary _ a b=>if ahead m then scripts(k 1)b(scripts(k 0)a out)else scripts(k 0)a(scripts(k 1)b out)
 |RAMInput.ternary _ a b c=>if ahead m then scripts(k 2)c(scripts(k 1)b(scripts(k 0)a out)) else scripts(k 0)a(scripts(k 1)b(scripts(k 2)c out))
 |RAMInput.quaternary _ a b c d=>if ahead m then scripts(k 3)d(scripts(k 2)c(scripts(k 1)b(scripts(k 0)a out)))
                            else scripts(k 0)a(scripts(k 1)b(scripts(k 2)c(scripts(k 3)d out)))end end.

Lemma projects x:forall m out,map pointed(choose m x out)=scripts m(logical x)(map pointed out).
Proof. induction x;intros m out;destruct m;cbn [logical choose scripts tag tag_node ahead map pointed fst snd];
 repeat rewrite roles_equal;repeat first [rewrite IHx|rewrite IHx1|rewrite IHx2|rewrite IHx3|rewrite IHx4];reflexivity. Qed.
Lemma omit x:forall out,scripts Drop x out=out.
Proof. induction x;intro out;cbn [scripts child ahead];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Definition rawpick:=(bool*ClosedTarget.tree)%type.
Definition to_node(p:rawpick):=(fst p,CompactRecords.raw_node(snd p)).
Definition compile(p:rawpick):=if fst p then AdaptiveMarker.mark 0(snd p) else AdaptiveMarker.embed(snd p).
Fixpoint inline(c:CompactMachine.code):list rawpick:=match c with
 |CompactMachine.occurrence _|CompactMachine.sort_code _=>[]
 |CompactMachine.use_code _ a=>inline a
 |CompactMachine.application_code _ b l r=>(true,b)::inline l++inline r
 |CompactMachine.product_code l r|CompactMachine.lambda_code l _ r|CompactMachine.cast_code l r _ _=>inline l++inline r end.
Definition decl(t:ClosedTarget.tree):list rawpick:=match t with ClosedTarget.node prod_tag a b=>[(false,a);(true,b)]|_=>[]end.
Fixpoint file(f:CompactMachine.library):list rawpick:=match f with CompactMachine.empty_lib=>[]|CompactMachine.next_entry prev c t=>decl t++inline c++file prev end.
Lemma take_node m x out:scripts(Take m)x out=(m,x)::out.
Proof. destruct x;reflexivity. Qed.
Lemma inline_script c:forall out,scripts ProofTerm(CompactRecords.proof_node c)out=map to_node(inline c)++out.
Proof.
 induction c;intro out;try destruct name;cbn [CompactRecords.proof_node scripts inline tag_node child ahead map List.app to_node fst snd];
 rewrite ?omit,?take_node,?IHc,?IHc1,?IHc2,?map_app,?app_assoc;reflexivity.
Qed.
Lemma decl_script t:forall out,scripts Statement(CompactRecords.raw_node t)out=map to_node(decl t)++out.
Proof. destruct t;try destruct o;intro out;cbn [CompactRecords.raw_node scripts decl tag_node child ahead map List.app to_node fst snd];
 rewrite ?omit,?take_node;reflexivity. Qed.
Lemma file_script f:forall out,scripts File(CompactRecords.library_node f)out=map to_node(file f)++out.
Proof. induction f;intro out;[reflexivity|];cbn [CompactRecords.library_node scripts file tag_node child ahead];
 rewrite decl_script,inline_script,IHf,!map_app,!app_assoc;reflexivity. Qed.
Lemma inline_correct c:map compile(inline c)=RadixOperands.inline_operands c.
Proof. induction c;cbn [inline RadixOperands.inline_operands map compile fst snd];rewrite ?map_app,?IHc1,?IHc2,?IHc;reflexivity. Qed.
Lemma file_correct f:map compile(file f)=RadixOperands.file_operands f.
Proof. induction f;[reflexivity|];cbn [file RadixOperands.file_operands];rewrite !map_app,inline_correct,IHf;
 destruct statement;try destruct o;reflexivity. Qed.
Theorem selected_operands x f:logical x=CompactRecords.library_node f->
 Forall2 meaning(choose File x [])(RadixOperands.file_operands f).
Proof.
 intro X;pose proof(projects x File [])as P;rewrite X,file_script,app_nil_r in P.
 rewrite <-file_correct;generalize P;generalize(choose File x []),(file f);clear.
 induction l as [|p ps IH];intros [|[b t] rs] E;try discriminate;[constructor|].
 cbn [map pointed to_node fst snd]in E;injection E as B T Tail;constructor;[exists t;split;[exact T|unfold compile;cbn [fst snd];rewrite B;reflexivity]|now apply IH].
Qed.
