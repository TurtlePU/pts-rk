From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeLoop RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests RadixRAMSpine RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMBindings RadixRAMTrie RadixPositiveErase RadixStoreErase RadixPositiveSpace RadixBackendWire RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition middle:=@RadixPositiveErase.label RadixRAMTreeLoop.label.
Definition pm:=RadixPositiveErase.pos RadixRAMTreeLoop.pos. Definition am:=RadixPositiveErase.aux RadixRAMTreeLoop.aux. Definition tabm:=RadixPositiveErase.table RadixRAMTreeLoop.pos RadixRAMTreeLoop.aux RadixRAMTreeLoop.table 10.
Inductive label:Set:=Old(s:middle)|Close|Write(b:bool).
Definition lift s:=Old(RadixPositiveErase.Old s).
Definition tag c:=Old(RadixPositiveErase.Ctl c).
Definition pos k:=match k with Old s=>pm s|_=>false end.
Definition aux k:=match k with Old s=>am s|_=>1 end.
Definition bits {A:Set} k:=rename lift(@RadixRAMTreeLoop.word A k).
Definition store {A:Set} t:=rename lift(@RadixRAMTreeLoop.store A t).
Definition bit {A:Set} b(o:term label A):=equation(bits(if b:bool then [true]else []))o.
Definition gather {A:Set} b(mem:list(term label A))(o:term label A):=RadixPositiveErase.batch tag mem(node(Write b)[o]).
Definition v:=@var label nat.
Definition table p n:option(graph label nat):=match n with Old s=>match p with Old q=>option_map(place Old)(tabm q s)|_=>None end
 |Close=>match p with Old(RadixPositiveErase.Old(RadixRAMTreeLoop.New(RadixRAMTreeLoop.Spent b)))=>Some(gather b(map v(seq 0 9))(v 9))|_=>None end
 |Write b=>match p with Old(RadixPositiveErase.Ctl RadixPositiveErase.Done)=>Some(bit b(v 0))|_=>None end end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(tabm p n). Proof. reflexivity. Qed.
Lemma base_rules p n:table(lift p)(lift n)=option_map(place lift)(RadixRAMTreeLoop.table p n).
Proof. unfold lift;rewrite inherited;change(tabm(RadixPositiveErase.Old p)(RadixPositiveErase.Old n))with(option_map(place RadixPositiveErase.Old)(RadixRAMTreeLoop.table p n));destruct(RadixRAMTreeLoop.table p n);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma support p n:table(tag p)(tag n)=option_map(place Old)(tabm(RadixPositiveErase.Ctl p)(RadixPositiveErase.Ctl n)). Proof. reflexivity. Qed.
Lemma template_sub (s:middle):place Old(RadixPositiveErase.template (@RadixPositiveErase.Ctl RadixRAMTreeLoop.label)(am s))=RadixPositiveErase.template tag(am s).
Proof. generalize(am s);intro n;unfold RadixPositiveErase.template,RadixPositiveErase.batch,RadixPositiveErase.ran,RadixPositiveErase.opterm;cbn [place rename map];f_equal;f_equal;f_equal.
 generalize(seq 0 n);induction l;[reflexivity|cbn [RadixPositiveErase.queue RadixPositiveErase.opterm map rename];now rewrite IHl]. Qed.
Lemma collect s:pos s=true->aux s<=10->table s(tag RadixPositiveErase.Erase)=Some(RadixPositiveErase.template tag(aux s)).
Proof. destruct s as[s| |b];try discriminate;intros P Ar;unfold tag;rewrite inherited;change(tabm s(RadixPositiveErase.Ctl RadixPositiveErase.Erase))with(if pm s&&(am s<=?10)then Some(RadixPositiveErase.template (@RadixPositiveErase.Ctl RadixRAMTreeLoop.label)(am s))else None);change(pm s=true)in P;change(am s<=10)in Ar;rewrite P,(proj2(Nat.leb_le _ _)Ar);cbn[andb option_map];now rewrite template_sub. Qed.
Lemma resume:table(tag RadixPositiveErase.Done)(tag RadixPositiveErase.Pending)=Some(RadixPositiveErase.restart tag). Proof. reflexivity. Qed.
Definition well {A:Set} mem:=forallb(@RadixPositiveErase.owned label A pos aux 10)mem=true.
Definition start {A:Set} b m src hd c env a bank orig sites(o:term label A):=equation(node(lift(RadixRAMTreeLoop.New(RadixRAMTreeLoop.Spent b)))[m;src;hd;c;env;a;bank;orig;sites])(node Close[o]).
Lemma finish {A:Set} b m src hd c env a bank orig sites(o:term label A):let mem:=[m;src;hd;c;env;a;bank;orig;sites]in well mem->exists n,RadixBackendWire.path pos table(start b m src hd c env a bank orig sites o)n n(bit b o)/\n=2+2*fold_right Nat.add 0(map agents mem).
Proof. intros mem Safe;destruct(@RadixPositiveErase.retire label tag pos aux table 10(fun h=>eq_refl)collect resume A mem(node(Write b)[o])Safe)as[k[Run K]].
 assert(Line:forall x n y,@RadixScatterNextLinearTrace.line _ A pos table x n y->RadixBackendWire.path pos table x n n y)by(intros x n y R;induction R;[constructor|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;eassumption|assumption]]).
 exists(1+(k+1));split;[eapply RadixBackendWire.link with(h:=gather b mem o);[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply Line;exact Run|apply RadixBackendWire.one,RadixBackendWire.firing;now destruct b]|lia]. Qed.
Definition trie s:=lift(RadixRAMTreeLoop.Old(RadixRAMDispatch.bnd(RadixRAMBindings.tr s))).
Lemma store_view {A:Set} t:@store A t=rename trie(@RadixRAMTrie.store A t).
Proof. unfold store,RadixRAMTreeLoop.store,RadixRAMDispatch.store,RadixRAMRankAnswer.store,RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma clean_store {A:Set} t:RadixPositiveErase.owned pos aux 10(@store A t)=true.
Proof. rewrite store_view;apply RadixStoreErase.weaken with(lim:=4);[lia|];eapply (@RadixStoreErase.lift _ _ _ trie RadixRAMTrie.pos pos RadixRAMTrie.aux aux 4);try reflexivity;apply RadixStoreErase.trie. Qed.
Lemma clean_word {A:Set} x:RadixPositiveErase.owned pos aux 10(@bits A x)=true.
Proof. apply RadixStoreErase.weaken with(lim:=4);[lia|];induction x;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|exact IHx]]. Qed.
Theorem reclaimed {A:Set} b raw src hd c env a bank orig slots(o:term label A):let mem:=[@store A raw;store src;store hd;bits c;store env;bits a;store bank;store orig;store slots]in exists n,RadixBackendWire.path pos table(start b(store raw)(store src)(store hd)(bits c)(store env)(bits a)(store bank)(store orig)(store slots)o)n n(bit b o)/\n=2+2*fold_right Nat.add 0(map agents mem).
Proof. intro mem;apply finish;unfold well;apply forallb_forall;intros x H;cbn[In]in H;repeat destruct H as[<-|H];try contradiction;auto using clean_store,clean_word. Qed.
Lemma extra p n g: (n=Close\/n=Write false\/n=Write true)->table p n=Some g->pos p=true/\pos n=false/\Permutation(free_names g)(seq 0(aux p+aux n))/\bound_linear g/\graph_arity aux g=true/\size g<=20.
Proof. intros[Eq|[Eq|Eq]];subst n;unfold table;destruct p as[[s|op]| |b];try discriminate;repeat match goal with |-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;
 intros E0;injection E0 as <-;repeat split;try reflexivity;try(apply conservation;reflexivity);try(apply internal_ok;reflexivity);cbn;lia. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g;destruct n as[n| |b];[destruct p as[p| |b];try discriminate;rewrite inherited;destruct(tabm p n)as[z|]eqn:R;try discriminate;intro E0;injection E0 as <-;
 eapply (@embedded _ _ Old pm pos am aux tabm 20 p n z(fun _=>eq_refl)(fun _=>eq_refl));[exact(@RadixPositiveErase.signature _ RadixRAMTreeLoop.pos RadixRAMTreeLoop.aux RadixRAMTreeLoop.table 10 20 RadixRAMTreeLoop.signature)|exact R]|eapply extra;tauto|eapply extra;destruct b;tauto]. Qed.
Definition labels:=map lift RadixRAMTreeLoop.labels++map tag[RadixPositiveErase.Erase;RadixPositiveErase.Done;RadixPositiveErase.Pending]++[Close;Write true;Write false].
Lemma finite_signature k:In k labels. Proof. destruct k as[[s|[]]| |[]];unfold labels;apply in_or_app.
 all:try solve[left;change(In(lift s)(map lift RadixRAMTreeLoop.labels));apply in_map,RadixRAMTreeLoop.finite_signature].
 all:right;cbn[map List.app In tag];tauto. Qed.
Theorem charged {A:Set}(g:graph label A) b raw src hd c env a bank orig slots(o:term label A)d:
 legal aux g->RadixBackendWire.path pos table g d d(start b(store raw)(store src)(store hd)(bits c)(store env)(bits a)(store bank)(store orig)(store slots)o)->
 exists n,RadixBackendWire.path pos table g n n(bit b o)/\n<=2+2*size g+41*d.
Proof. intros Leg Run;destruct(@reclaimed A b raw src hd c env a bank orig slots o)as[k[Finish Cost]];pose proof(@RadixPositiveSpace.wire_size label pos aux table 20 signature A _ _ _ _ Run Leg)as Limit;exists(d+k);split;[eapply RadixBackendWire.link;eassumption|cbn[start size agents fold_right map]in Cost,Limit;lia]. Qed.
Print Assumptions charged.
Print Assumptions reclaimed.
Print Assumptions signature.
Print Assumptions finite_signature.
