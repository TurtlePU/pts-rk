From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixInternKeys RadixInternTree.
From PTSrk.ExplicitPTS.research Require RadixInternNumber RadixOperandScalar.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module N:=RadixInternNumber.
Fixpoint count(ts:list syntax):=match ts with []=>0|t::tl=>nodes t+count tl end.
Fixpoint forest_tokens f p ts:=match ts with []=>[]|t::tl=>forest_tokens f(p+nodes t)tl++tokens f p t end.
Fixpoint classified(t:syntax):Prop:=match t with Atom op=>N.kind op=false
 |Binary op l r=>N.kind op=true /\ classified l /\ classified r end.
Lemma size t:length(flatten t)=nodes t.
Proof. induction t;[reflexivity|cbn;rewrite length_app,IHt1,IHt2;lia]. Qed.
Lemma forest_size ts:length(flat_map flatten ts)=count ts.
Proof. induction ts;[reflexivity|cbn;now rewrite length_app,size,IHts]. Qed.
Lemma reverse_app f xs:forall p ys acc,N.reverse_words f p(xs++ys)acc=
 N.reverse_words f(p+length xs)ys(N.reverse_words f p xs acc).
Proof. induction xs;intros;cbn [N.reverse_words List.app length];[now rewrite Nat.add_0_r|].
 rewrite IHxs;f_equal;lia. Qed.
Lemma reverse_tree f t:classified t->forall p acc,N.reverse_words f p(flatten t)acc=tokens f p t++acc.
Proof. induction t as[op|op l L r R];intros Cl p acc;cbn [tokens flatten List.app N.reverse_words];unfold N.row at 1.
 - change(N.kind op=false)in Cl;now rewrite Cl.
 - destruct Cl as [Root[LL RR]];rewrite Root,reverse_app,size,L,R by assumption;rewrite <-!app_assoc;reflexivity.
Qed.
Lemma reverse_forest f ts:Forall classified ts->forall p acc,N.reverse_words f p(flat_map flatten ts)acc=forest_tokens f p ts++acc.
Proof. induction 1;intros;[reflexivity|cbn [flat_map forest_tokens];rewrite reverse_app,size,reverse_tree,IHForall by assumption;now rewrite app_assoc]. Qed.
Theorem forest {A:Set} f ts:Forall(fixed f)ts->forall p m rs xs stk acc(o:term S.label A),
 p+count ts<=2^f->valid f m rs->frontier(p+count ts)rs->
 exists m' rs' roots ids d, valid f m' rs' /\ extends rs rs' /\ frontier p rs' /\
 Forall2(has rs')ts roots /\ Forall2(has rs')(flat_map preorder ts)ids /\
 W.path S.pos S.table(run(forest_tokens f p ts++xs)m stk acc o)d d(run xs m'(roots++stk)(ids++acc)o) /\ d<=fee f*count ts.
Proof.
 induction 1 as[|t ts Fixed All IH];intros p m rs xs stk acc o B Good Fr.
 - exists m,rs,[],[],0;split;[exact Good|];split;[unfold extends;auto|];split;[change(frontier(p+0)rs)in Fr;now rewrite Nat.add_0_r in Fr|].
   split;[constructor|];split;[constructor|];split;[constructor|lia].
 - change(p+(nodes t+count ts)<=2^f)in B;change(frontier(p+(nodes t+count ts))rs)in Fr.
   destruct(IH(p+nodes t)m rs(tokens f p t++xs)stk acc o ltac:(lia) Good ltac:(rewrite <-Nat.add_assoc;exact Fr))
    as(mr & sr & rr & ir & dr & Gr & ER & FrR & RootR & IdR & RunR & CR).
   destruct(@tree A f t Fixed p mr sr xs (rr++stk)(ir++acc)o ltac:(lia) Gr FrR)
    as(ml & sl & id & il & dl & Gl & HL & EL & FrL & IdL & RunL & CL).
   exists ml,sl,(id::rr),(il++ir),(dr+dl).
   split;[exact Gl|];split;[intros z Z;auto|];split;[exact FrL|];split.
   + constructor;[exact HL|apply(preserve_rows EL),RootR].
   + split;[cbn [flat_map];apply Forall2_app;[exact IdL|apply(preserve_rows EL),IdR]|];split.
     * cbn [forest_tokens List.app];rewrite <-!app_assoc;eapply W.link;[exact RunR|exact RunL].
     * cbn[count];rewrite Nat.mul_add_distr_l;lia.
Qed.
Lemma sub_tape {A B:Set} xs(f:A->term N.label B):sub_term f(rename N.K(@S.stream A xs))=N.tape xs.
Proof. induction xs as[|[b op p]xs IH];[reflexivity|].
 change(N.sc(S.Cell b)[sub_term f(rename N.K(S.word op));sub_term f(rename N.K(S.word p));sub_term f(rename N.K(S.stream xs))]=
 N.sc(S.Cell b)[N.word op;N.word p;N.tape xs]);now rewrite !N.ground,IH. Qed.
Lemma sub_words {A B:Set} xs(f:A->term N.label B):sub_term f(rename N.K(@S.words A xs))=N.words xs.
Proof. induction xs;[reflexivity|];change(N.sc S.Cons[sub_term f(rename N.K(S.word a));sub_term f(rename N.K(S.words xs))]=N.sc S.Cons[N.word a;N.words xs]);
 now rewrite N.ground,IHxs. Qed.
Definition store {A:Set} m:=rename N.K(@S.store A m).
Lemma sub_store {A B:Set} m(f:A->term N.label B):sub_term f(rename N.K(@S.store A m))=store m.
Proof. induction m as[|v|l L r R];[reflexivity| |].
 - change(N.k P.Tip[sub_term f(rename N.K(S.word(P.id_of v)))]=N.k P.Tip[N.word(P.id_of v)]);now rewrite N.ground.
 - change(N.k P.Branch[sub_term f(rename N.K(S.store l));sub_term f(rename N.K(S.store r))]=N.k P.Branch[store l;store r]);now rewrite L,R.
Qed.
Definition finish {A:Set} m roots ids(o:term N.label A):=equation(N.sc S.Bank[store m;N.words roots;N.words ids])o.
Lemma width_flat f t:fixed f t->Forall(fun x:list bool=>length x=f)(flatten t).
Proof. induction t;intros T;constructor;cbn [fixed]in T;intuition;try constructor;apply Forall_app;intuition. Qed.
Lemma file_width f ts:Forall(fixed f)ts->Forall(fun x:list bool=>length x=f)(flat_map flatten ts).
Proof. induction 1.
 - apply Forall_nil.
 - cbn [flat_map];apply Forall_app;split;[exact(@width_flat f x H)|exact IHForall].
Qed.
Theorem names {A:Set} f ts:2<=f->Forall(fixed f)ts->Forall classified ts->count ts<2^f->forall(o:term N.label A),
 exists m rs roots ids d,valid f m rs /\ Forall2(has rs)ts roots /\ Forall2(has rs)(flat_map preorder ts)ids /\
 W.path N.pos N.table(N.start f 0(flat_map flatten ts)[]o)d d(finish m roots ids o) /\ d<=(26*f+30)*count ts+f+4.
Proof.
 intros F Fixed Kind Bound o;assert(L:Forall(fun x:list bool=>2<=length x)(flat_map flatten ts)).
 { pose proof(@file_width f ts Fixed)as All;eapply Forall_impl;[|exact All];cbn;intros x H;lia. }
 destruct(@N.number A f _ L 0 [] o ltac:(rewrite forest_size;cbn;lia))as[e[Start E]].
 rewrite (reverse_forest f Kind),app_nil_r in Start;rewrite forest_size in E.
 destruct(@forest unit f ts Fixed 0 RadixRAMTrie.Empty [] [] [] [](var tt) ltac:(cbn;lia) (empty f) ltac:(intros z I;contradiction))
  as(m & rs & roots & ids & d & Good & Ext & Fr & HR & HI & Steps & D).
 rewrite !app_nil_r in Steps;pose proof(@W.transferred _ _ _ _ N.K(fun _:unit=>o) S.pos N.pos S.table N.table(fun _=>eq_refl)N.inherited _ _ _ _ Steps)as Machine.
 cbn [graft place run S.scan S.c rename sub_graph sub_term map]in Machine.
 rewrite !sub_tape,!sub_words,!sub_store in Machine.
 exists m,rs,roots,ids,(e+(d+1));split;[exact Good|];split;[exact HR|];split;[exact HI|];split.
 - eapply W.link;[exact Start|];eapply W.link;[exact Machine|apply W.one,W.firing;reflexivity].
 - unfold fee in D;rewrite !Nat.mul_add_distr_r in D,E|-*;lia.
Qed.
Print Assumptions names.
Lemma leading w a b n:N.kind(digits(S(S w))(RadixOperandScalar.bitnum a(RadixOperandScalar.bitnum b n)))=a&&b.
Proof. rewrite !RadixOperandScalar.digits_bit;reflexivity. Qed.
Lemma tag_bits w t:N.kind(digits(S(S w))(token_word t))=match t with binary_token _=>true|_=>false end.
Proof.
 destruct t as [i|i|i|[| |]];cbn [token_word].
 - replace(4*i)with(RadixOperandScalar.bitnum false(RadixOperandScalar.bitnum false i))by(unfold RadixOperandScalar.bitnum;cbn [Nat.b2n];lia);apply leading.
 - replace(4*i+1)with(RadixOperandScalar.bitnum true(RadixOperandScalar.bitnum false i))by(unfold RadixOperandScalar.bitnum;cbn [Nat.b2n];lia);apply leading.
 - replace(4*i+2)with(RadixOperandScalar.bitnum false(RadixOperandScalar.bitnum true i))by(unfold RadixOperandScalar.bitnum;cbn [Nat.b2n];lia);apply leading.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Lemma encoded_class w t:classified(encode(S(S w))t).
Proof. induction t;try solve[apply tag_bits];cbn [encode classified];split;[apply(tag_bits w(binary_token o))|auto]. Qed.
Lemma encoded_width f t:fixed f(encode f t).
Proof. induction t;cbn [encode fixed];rewrite digits_length;auto. Qed.
Definition source ts:=flat_map prefix ts.
Lemma encoded_flat f ts:flat_map flatten(map(encode f)ts)=map(fun z=>digits f(token_word z))(source ts).
Proof. induction ts;[reflexivity|cbn [source flat_map map];rewrite encoded_words,map_app,IHts;reflexivity]. Qed.
Definition roots(t:ClosedTarget.tree):=map (@fst ClosedTarget.tree nat)(OccurrenceViews.roots t 0).
Lemma source_roots t:forall p,roots t=map (@fst ClosedTarget.tree nat)(OccurrenceViews.roots t p).
Proof. induction t;intros p;try reflexivity;unfold roots;cbn [OccurrenceViews.roots map];rewrite !map_app.
 f_equal;f_equal;[transitivity(roots t1)|transitivity(roots t2)];auto using eq_sym.
Qed.
Lemma preorder_encoded f t:preorder(encode f t)=map(encode f)(roots t).
Proof. induction t;try reflexivity;cbn [encode preorder];rewrite IHt1,IHt2.
 rewrite (source_roots t1 1),(source_roots t2 (1+ClosedTarget.size t1));unfold roots;cbn [OccurrenceViews.roots map];rewrite !map_app;reflexivity.
Qed.
Lemma rows_by_index {A B}(R:A->B->Prop)xs ys:Forall2 R xs ys->forall i x y,nth_error xs i=Some x->nth_error ys i=Some y->R x y.
Proof. induction 1;intros [|i] a b X Y;try discriminate;[injection X as <-;now injection Y as <-|eapply IHForall2;eassumption]. Qed.
Lemma roots_node op l r:roots(ClosedTarget.node op l r)=ClosedTarget.node op l r::roots l++roots r.
Proof. unfold roots at 1;cbn [OccurrenceViews.roots map];rewrite map_app,(source_roots l 1),(source_roots r (1+ClosedTarget.size l));reflexivity. Qed.
Lemma subtree_fields (P:token->Prop)t:Forall P(prefix t)->Forall(fun u=>Forall P(prefix u))(roots t).
Proof. induction t;intro H;try solve[constructor;[exact H|constructor]].
 rewrite roots_node;constructor;[exact H|]. inversion H as[|a rest Head Tail];subst.
 apply Forall_app in Tail as[L R];apply Forall_app;split;auto.
Qed.
Lemma source_fields(P:token->Prop)ts:Forall P(source ts)->Forall(fun u=>Forall P(prefix u))(flat_map roots ts).
Proof. induction ts;intro Safe;[constructor|cbn [flat_map];apply Forall_app].
 change(Forall P(prefix a++source ts))in Safe;apply Forall_app in Safe as[H T];split;[apply subtree_fields,H|apply IHts,T].
Qed.
Theorem source_names {A:Set} w ts:length(source ts)<2^(S(S w))->
 Forall(fun z=>token_word z<2^(S(S w)))(source ts)->forall(o:term N.label A),
 let f:=S(S w) in let xs:=flat_map roots ts in
 exists m rs rootids ids d, valid f m rs /\ Forall2(has rs)(map(encode f)ts)rootids /\
 Forall2(has rs)(map(encode f)xs)ids /\
 (forall i j x y a b,nth_error xs i=Some x->nth_error xs j=Some y->
   nth_error ids i=Some a->nth_error ids j=Some b->(a=b <->x=y)) /\
 W.path N.pos N.table(N.start f 0(map(fun z=>digits f(token_word z))(source ts))[]o)d d(finish m rootids ids o) /\
 d<=(26*f+30)*length(source ts)+f+4.
Proof.
 intros Bound Safe o f xs;assert(F:Forall(fixed f)(map(encode f)ts))by(rewrite Forall_map;apply Forall_forall;intros;apply encoded_width).
 assert(C:Forall classified(map(encode f)ts))by(rewrite Forall_map;apply Forall_forall;intros;apply encoded_class).
 assert(L:count(map(encode f)ts)=length(source ts))by(rewrite <-forest_size,encoded_flat,length_map;reflexivity).
 destruct(@names A f _ ltac:(unfold f;lia) F C ltac:(rewrite L;exact Bound)o)as(m & rs & rr & ids & d & M & R & G & Run & D).
 rewrite encoded_flat in Run;rewrite L in D.
 assert(X:flat_map preorder(map(encode f)ts)=map(encode f)xs).
 { unfold xs;clear;induction ts;[reflexivity|cbn [flat_map map];rewrite preorder_encoded,map_app,IHts;reflexivity]. }
 exists m,rs,rr,ids,d;split;[exact M|];split;[exact R|];split;[now rewrite <-X|];split;[|auto].
 intros i j x y a b U V I J;rewrite X in G;pose proof(@rows_by_index _ _ _ _ _ G i _ _ ltac:(now rewrite nth_error_map,U) I)as Ix;
 pose proof(@rows_by_index _ _ _ _ _ G j _ _ ltac:(now rewrite nth_error_map,V) J)as Jy.
 rewrite <-(unique M Ix Jy);apply encoding_exact;pose proof(@source_fields _ ts Safe)as FS;fold xs in FS;
 apply(proj1(Forall_forall _ _)FS);eapply nth_error_In;eassumption.
Qed.
Print Assumptions source_names.
