From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendIndexed RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module I:=RadixBackendIndexed. Module R:=I.R. Module Rows:=I.Rows. Module W:=RadixBackendWire.

(** The least significant digit selects the first fork. Empty subtries
    occupy one terminal regardless of their remaining height. Updates
    return the previous value. Reads rebuild the borrowed search path. *)
Inductive trie:=Empty|Leaf(v:I.entry)|Fork(l r:trie).
Fixpoint read k t:=match k,t with [],Leaf v=>Some v|b::bs,Fork l r=>read bs(if b:bool then r else l)|_,_=>None end.
Fixpoint write k (v:I.entry)t:=match k with []=>Leaf v|b::bs=>let '(l,r):=match t with Fork l r=>(l,r)|_=>(Empty,Empty)end in
 if b:bool then Fork l(write bs v r) else Fork(write bs v l)r end.
Inductive fits:nat->trie->Prop:=empty h:fits h Empty|leaf v:fits 0(Leaf v)|fork h l r:fits h l->fits h r->fits(S h)(Fork l r).
Lemma update_shape k v t:fits(length k)t->fits(length k)(write k v t).
Proof. revert t;induction k as[|b k IH];intros t H;[constructor|];destruct t;inversion H;subst;cbn [write];destruct b;constructor;auto using fits. Qed.
Lemma empty_read k:read k Empty=None. Proof. destruct k;reflexivity. Qed.

Lemma read_write k v t:fits(length k)t->forall j,length k=length j->read j(write k v t)=if list_eq_dec Bool.bool_dec k j then Some v else read j t.
Proof.
 revert t;induction k as[|b k IH];intros t Good [|c j] Len;cbn[length]in Len;try discriminate;[reflexivity|].
 assert(L:length k=length j)by lia;destruct t as[|a|l r];inversion Good;subst;cbn[write];destruct b,c;cbn[read];
 try rewrite IH by auto using fits;destruct(list_eq_dec Bool.bool_dec k j)as[->|N];
 repeat match goal with |-context[list_eq_dec _ ?u ?v]=>destruct(list_eq_dec Bool.bool_dec u v);try congruence end;now rewrite ?empty_read.
Qed.
Lemma digits_unique k:forall j,length k=length j->number k=number j->k=j.
Proof. induction k as[|[|] k IH];intros[|[|] j]L N;try discriminate;cbn [number length Nat.b2n]in *;try lia;try reflexivity;f_equal;apply IH;lia. Qed.
Inductive control:Set:=Nil|Tip|Pair|None_|Value(id:R.small)|Read|Put|Miss|Clone|AtLeaf|ReadKey|PutKey|PutEmpty|PutLeaf
 |Back(side:bool)|Reply|CopyEnd(id:R.small)|CopyArg(id:R.small).
Inductive label:Set:=Old(s:I.label)|New(c:control).
Definition hd h:=Old(I.hd h).
Definition rowop s:=Old(I.rowop s).
Definition core s:=Old(I.core s).
Definition pos k:=match k with Old s=>I.pos s|New Nil|New Tip|New Pair|New None_|New(Value _)|New Reply=>true|_=>false end.
Definition aux k:=match k with Old s=>I.aux s|New Nil|New None_=>0|New Tip|New Miss|New Clone=>1
 |New Pair|New(Value _)|New Reply|New Read|New(Back _)|New PutEmpty|New AtLeaf|New(CopyArg _)=>2
 |New ReadKey|New Put|New PutLeaf|New(CopyEnd _)=>3|_=>4 end.
Definition word {A:Set} bs:=@datum label hd A (fun _=>node(hd E)[]) (stream bs).
Definition payload {A:Set}(v:I.entry):RAMPortGraph.term label A:=let '(id,arg,e):=v in node(New(Value id))[word arg;word e].
Definition value {A:Set}(p:option I.entry):RAMPortGraph.term label A:=match p with None=>node(New None_)[]|Some v=>payload v end.
Fixpoint store {A:Set}(t:trie):RAMPortGraph.term label A:=match t with Empty=>node(New Nil)[]|Leaf v=>node(New Tip)[payload v]|Fork l r=>node(New Pair)[store l;store r]end.
Definition get {A:Set}(t k o:RAMPortGraph.term label A):=equation t(node(New Read)[k;o]).
Definition set_at {A:Set}(t k v o:RAMPortGraph.term label A):=equation t(node(New Put)[k;v;o]).
Definition reply {A:Set}(t v o:RAMPortGraph.term label A):=equation(node(New Reply)[t;v])o.
Definition back {A:Set} b(sibling o:RAMPortGraph.term label A):=node(New(Back b))[sibling;o].
Definition table x y:option(graph label nat):=let v:=@var label nat in let nil:=node(New Nil)[] in let absent:=node(New None_)[] in match x,y with
 |Old a,Old b=>option_map(place Old)(I.table a b)
 |New Nil,New Read=>Some(equation(v 0)(node(core R.Drop)[node(New Miss)[v 1]]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old R.Gone)))))))),New Miss=>Some(reply nil absent(v 0))
 |New Pair,New Read=>Some(equation(v 2)(node(New ReadKey)[v 0;v 1;v 3]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data(Digit b)))))))))),New ReadKey=>
    if b then Some(get(v 2)(v 0)(back true(v 1)(v 3)))else Some(get(v 1)(v 0)(back false(v 2)(v 3)))
 |New Tip,New Read=>Some(equation(v 1)(node(New AtLeaf)[v 0;v 2]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data E))))))))),New AtLeaf=>Some(equation(v 0)(node(New Clone)[v 1]))
 |New(Value id),New Clone=>Some(equation(v 0)(node(rowop Rows.Copy)[node(New(CopyArg id))[v 1;v 2]]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.New Rows.Copied)))))))),New(CopyArg id)=>
    Some(equation(v 2)(node(rowop Rows.Copy)[node(New(CopyEnd id))[v 0;v 1;v 3]]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.New Rows.Copied)))))))),New(CopyEnd id)=>
    Some(reply(node(New Tip)[node(New(Value id))[v 2;v 0]])(node(New(Value id))[v 3;v 1])(v 4))
 |New Reply,New(Back false)=>Some(reply(node(New Pair)[v 0;v 2])(v 1)(v 3))
 |New Reply,New(Back true)=>Some(reply(node(New Pair)[v 2;v 0])(v 1)(v 3))
 |New Nil,New Put=>Some(equation(v 0)(node(New PutEmpty)[v 1;v 2]))
 |New Tip,New Put=>Some(equation(v 1)(node(New PutLeaf)[v 0;v 2;v 3]))
 |New Pair,New Put=>Some(equation(v 2)(node(New PutKey)[v 0;v 1;v 3;v 4]))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data E))))))))),New PutEmpty=>Some(reply(node(New Tip)[v 0])absent(v 1))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data E))))))))),New PutLeaf=>Some(reply(node(New Tip)[v 1])(v 0)(v 2))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data(Digit b)))))))))),New PutEmpty=>Some(set_at nil(v 0)(v 1)(back b nil(v 2)))
 |Old(I.Old(I.X.Old(I.B.Old(I.T.Old(I.S.Old(I.S.F.Old(I.Bits.Old(Rows.Old(R.Data(Digit b)))))))))),New PutKey=>
    if b then Some(set_at(v 2)(v 0)(v 3)(back true(v 1)(v 4)))else Some(set_at(v 1)(v 0)(v 3)(back false(v 2)(v 4)))
 |_,_=>None end.
Lemma inherited x y:table(Old x)(Old y)=option_map(place Old)(I.table x y).
Proof. destruct x as [[[[[[[[x|x]|x]|x]|x]|x]|x]|x]|x];destruct x;try destruct h;reflexivity. Qed.
Definition tested p n:=match p,n with Old _,Old _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&bound_ok g && graph_arity aux g &&(size g<=?8)end end.
Lemma local_rows p n:tested p n=true.
Proof.
 destruct p as[p|p],n as[n|n];try reflexivity.
 all:repeat match goal with |x:I.label|-_=>destruct x|x:I.X.label|-_=>destruct x|x:I.B.label|-_=>destruct x|x:I.T.label|-_=>destruct x
 |x:I.S.label|-_=>destruct x|x:I.S.F.label|-_=>destruct x|x:I.Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x
 |x:R.symbol|-_=>destruct x|x:head|-_=>destruct x|x:Rows.local|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity.
 all:repeat match goal with b:bool|-_=>destruct b end;reflexivity.
Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g Q;pose proof(local_rows p n)as H;destruct p as[p|p],n as[n|n].
 { rewrite inherited in Q;destruct(I.table p n)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   apply (embedded Old I.pos pos I.aux aux I.table 12 p n z (fun _=>eq_refl)(fun _=>eq_refl)I.signature R0). }
 all:cbn [tested] in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} bs(f:A->term label D):sub_term f(rename Old(@I.word A bs))=word bs.
Proof. unfold I.word,word;induction bs;cbn [stream datum rename sub_term map];rewrite ?IHbs;reflexivity. Qed.
Lemma copy_word {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(rowop Rows.Copy)[o]))(1+2*length bs)(1+2*length bs)
 (equation(node(rowop Rows.Copied)[word bs;word bs])o).
Proof. pose proof(@I.copy_end unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)I.pos pos I.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(core R.Drop)[o]))(1+length bs)(1+length bs)(equation(node(core R.Gone)[])o).
Proof. pose proof(@I.erase unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)I.pos pos I.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite sub_word in Run. Qed.
Definition entry_fee(p:option I.entry):=match p with None=>0|Some((_,a),e)=>length a+length e end.
Lemma clone {A:Set} v(o:term label A):exists d,W.path pos table(get(store(Leaf v))(word [])o)d d(reply(store(Leaf v))(payload v)o)/\d<=2*entry_fee(Some v)+8.
Proof. destruct v as[[s a] e];exists(1+(1+(1+((1+2*length a)+(1+((1+2*length e)+1))))));split;[|cbn[entry_fee];lia].
 do 3(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply copy_word|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy_word|apply W.one,W.firing;reflexivity]. Qed.
Lemma missing {A:Set} k(o:term label A):exists d,W.path pos table(get(store Empty)(word k)o)d d(reply(store Empty)(value None)o)/\d<=length k+3.
Proof. exists(1+((1+length k)+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]|lia]. Qed.
Theorem read_path {A:Set} k:forall t, fits(length k)t->forall(o:term label A),exists d,
 W.path pos table(get(store t)(word k)o)d d(reply(store t)(value(read k t))o)/\d<=3*length k+2*entry_fee(read k t)+8.
Proof.
 induction k as[|b k IH];intros t Well o;destruct t as[|v|l r];inversion Well;subst.
 - destruct(@missing A [] o)as[d[P C]];exists d;auto;split;auto;cbn in *;lia.
 - apply clone.
 - destruct(@missing A (b::k)o)as[d[P C]];exists d;split;[exact P|cbn [read entry_fee length]in *;lia].
 - destruct b;cbn [length read].
   + destruct(IH r ltac:(assumption)(back true(store l)o))as[d[P C]];exists(1+(1+(d+1)));split;[|lia].
     do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact P|apply W.one,W.firing;reflexivity].
   + destruct(IH l ltac:(assumption)(back false(store r)o))as[d[P C]];exists(1+(1+(d+1)));split;[|lia].
     do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact P|apply W.one,W.firing;reflexivity].
Qed.
Theorem write_path {A:Set} k:forall t, fits(length k)t->forall v(o:term label A),
 W.path pos table(set_at(store t)(word k)(payload v)o)(3*length k+2)(3*length k+2)
 (reply(store(write k v t))(value(read k t))o).
Proof.
 induction k as[|b k IH];intros t Well v o;destruct t as[|old|l r];inversion Well;subst;
 try solve[eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]].
 all:replace(3*length(b::k)+2)with(1+(1+((3*length k+2)+1)))by(cbn[length];lia).
 - pose proof(IH Empty (empty _) v(back b(store Empty)o))as P;rewrite empty_read in P;destruct b;do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact P|apply W.one,W.firing;reflexivity|exact P|apply W.one,W.firing;reflexivity].
 - destruct b;do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;
   [apply(IH r ltac:(assumption)v)|apply W.one,W.firing;reflexivity|apply(IH l ltac:(assumption)v)|apply W.one,W.firing;reflexivity].
Qed.
Definition controls:=[Nil;Tip;Pair;None_;Read;Put;Miss;Clone;AtLeaf;ReadKey;PutKey;PutEmpty;PutLeaf;Back false;Back true;Reply]++
 flat_map(fun s=>[Value s;CopyEnd s;CopyArg s])R.smalls.
Definition labels:=map Old I.labels++map New controls.
Theorem finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,I.finite_signature|right;apply in_map];unfold controls;apply in_or_app;destruct c;
 try solve[left;try destruct side;cbn;tauto]. all:right;apply in_flat_map;exists id;split;[apply R.all_small|cbn;tauto]. Qed.
Print Assumptions read_write.
Print Assumptions read_path.
Print Assumptions write_path.
Print Assumptions signature.
Print Assumptions finite_signature.
