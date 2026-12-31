From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMTrie RadixBackendRecord RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A subtree receives the site of its first visit as its identifier. A
    later visit borrows that identifier from the leaf, leaving the original
    copy in the dictionary. No global name counter is needed. *)
Inductive label:Set:=End|Bit(b:bool)|Empty|Tip|Branch|Reply|Twins|Done
 |Intern|Select|Vacant|AtTip|Back(side:bool)|Drop|AfterDrop|Copy|Restore(b:bool)|Install.
Definition pos s:=match s with End|Bit _|Empty|Tip|Branch|Reply|Twins|Done=>true|_=>false end.
Definition aux s:=match s with End|Empty|Done=>0|Bit _|Tip|Drop|Copy|Restore _|Install=>1
 |Branch|Reply|Twins|Vacant|Back _|AfterDrop=>2|Intern|AtTip=>3|Select=>4 end.
Definition enter {A:Set}(t k p o:term label A):=equation t(node Intern[k;p;o]).
Definition returned {A:Set}(t id o:term label A):=equation(node Reply[t;id])o.
Definition twinned {A:Set}(x y o:term label A):=equation(node Twins[x;y])o.
Definition table(p n:label):option(graph label nat):=let v:=@var label nat in let nil:=node Empty[] in match p,n with
 |Branch,Intern=>Some(equation(v 2)(node Select[v 0;v 1;v 3;v 4]))
 |Bit false,Select=>Some(enter(v 1)(v 0)(v 3)(node(Back false)[v 2;v 4]))
 |Bit true,Select=>Some(enter(v 2)(v 0)(v 3)(node(Back true)[v 1;v 4]))
 |Empty,Intern=>Some(equation(v 0)(node Vacant[v 1;v 2]))
 |Bit b,Vacant=>Some(enter nil(v 0)(v 1)(node(Back b)[nil;v 2]))
 |End,Vacant=>Some(equation(v 0)(node Copy[node Install[v 1]]))
 |Tip,Intern=>Some(equation(v 1)(node AtTip[v 0;v 2;v 3]))
 |End,AtTip=>Some(equation(v 1)(node Drop[node AfterDrop[v 0;v 2]]))
 |Bit _,Drop=>Some(equation(v 0)(node Drop[v 1]))
 |End,Drop=>Some(equation(node Done[])(v 0))
 |Done,AfterDrop=>Some(equation(v 0)(node Copy[node Install[v 1]]))
 |Bit b,Copy=>Some(equation(v 0)(node Copy[node(Restore b)[v 1]]))
 |End,Copy=>Some(twinned(node End[])(node End[])(v 0))
 |Twins,Restore b=>Some(twinned(node(Bit b)[v 0])(node(Bit b)[v 1])(v 2))
 |Twins,Install=>Some(returned(node Tip[v 0])(v 1)(v 2))
 |Reply,Back false=>Some(returned(node Branch[v 0;v 2])(v 1)(v 3))
 |Reply,Back true=>Some(returned(node Branch[v 2;v 0])(v 1)(v 3))
 |_,_=>None end.
Definition labels:=[End;Bit false;Bit true;Empty;Tip;Branch;Reply;Twins;Done;Intern;Select;Vacant;AtTip;
 Back false;Back true;Drop;AfterDrop;Copy;Restore false;Restore true;Install].
Lemma finite s:In s labels.
Proof. destruct s;try destruct b;try destruct side;cbn;tauto. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?5)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 5.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] G] Z];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set}(bs:list bool):term label A:=match bs with []=>node End[]|b::tl=>node(Bit b)[word tl]end.
Definition id_of(v:RadixRAMTrie.I.entry):=snd(fst v).
Definition entry bs:RadixRAMTrie.I.entry:=((RadixBackendRecord.zero,bs),[]).
Fixpoint store {A:Set}(t:RadixRAMTrie.trie):term label A:=match t with
 |RadixRAMTrie.Empty=>node Empty[]|RadixRAMTrie.Leaf v=>node Tip[word(id_of v)]
 |RadixRAMTrie.Fork l r=>node Branch[store l;store r]end.
Definition update k p t:=match RadixRAMTrie.read k t with Some _=>t|None=>RadixRAMTrie.write k(entry p)t end.
Definition assigned k p t:=match RadixRAMTrie.read k t with Some v=>id_of v|None=>p end.
Lemma drop {A:Set} bs(o:term label A):RadixBackendWire.path pos table(equation(word bs)(node Drop[o]))
 (S(length bs))(S(length bs))(equation(node Done[])o).
Proof. revert o;induction bs;intro o;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
 destruct a. all:eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHbs]. Qed.
Lemma copy {A:Set} bs(o:term label A):RadixBackendWire.path pos table(equation(word bs)(node Copy[o]))
 (1+2*length bs)(1+2*length bs)(twinned(word bs)(word bs)o).
Proof. revert o;induction bs as [|b bs IH];intro o;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 destruct b;eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.link;[apply IH|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|apply RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.link;[apply IH|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]]. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Theorem intern {A:Set} k:forall p t,RadixRAMTrie.fits(length k)t->forall(o:term label A),exists d,
 RadixBackendWire.path pos table(enter(store t)(word k)(word p)o)d d
 (returned(store(update k p t))(word(assigned k p t))o) /\ d<=3*length k+length p+2*length(assigned k p t)+6.
Proof.
 induction k as [|b k IH];intros p t Good o;destruct t as [|v|l r];inversion Good;subst.
 - eexists;split;[step1;step1;eapply RadixBackendWire.link;[apply copy|fire]|cbn;lia].
 - eexists;split;[step1;step1;eapply RadixBackendWire.link;[apply drop|];step1;eapply RadixBackendWire.link;[apply copy|fire]|cbn;lia].
 - destruct(IH p RadixRAMTrie.Empty (RadixRAMTrie.empty _) (node(Back b)[store RadixRAMTrie.Empty;o]))as[d[Run C]].
   unfold assigned,update in Run,C|-*;rewrite !RadixRAMTrie.empty_read in Run,C|-*.
   destruct b. all:exists(1+(1+(d+1)));split;[step1;step1;eapply RadixBackendWire.link;[exact Run|fire]|cbn[length];lia].
 - destruct b.
   + destruct(IH p r ltac:(assumption)(node(Back true)[store l;o]))as[d[Run C]].
     exists(1+(1+(d+1)));split;[|change (1+(1+(d+1))<=3*S(length k)+length p+2*length(assigned k p r)+6);lia].
     step1;step1;eapply RadixBackendWire.link;[exact Run|].
     unfold update;cbn [RadixRAMTrie.read];destruct(RadixRAMTrie.read k r);fire.
   + destruct(IH p l ltac:(assumption)(node(Back false)[store r;o]))as[d[Run C]].
     exists(1+(1+(d+1)));split;[|change (1+(1+(d+1))<=3*S(length k)+length p+2*length(assigned k p l)+6);lia].
     step1;step1;eapply RadixBackendWire.link;[exact Run|].
     unfold update;cbn [RadixRAMTrie.read];destruct(RadixRAMTrie.read k l);fire.
Qed.
Print Assumptions intern.
Print Assumptions signature.
