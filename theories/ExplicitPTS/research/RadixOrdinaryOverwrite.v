From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendStream RadixPositionPorts RadixPositionScan RadixPositionTable RadixOrdinaryCompare RadixOrdinaryLift RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive label:Set:=K(s:RadixOrdinaryCompare.label)|Erase.
Definition base s:=K(RadixOrdinaryCompare.K s).
Definition mem s:=base(RadixPositionPorts.Mem s).
Definition cmd s:=base(RadixPositionPorts.C s).
Definition pos s:=match s with K k=>RadixOrdinaryCompare.pos k|_=>false end.
Definition aux s:=match s with K k=>RadixOrdinaryCompare.aux k|_=>2 end.
Definition er {U:Set}(x y:term label U):=node Erase[x;y].
Definition v:=@var label nat.
Definition replace:=equation(v 0)(er(v 1)(er(v 3)(node(cmd RadixPositionPorts.MapDir)[v 2;v 4]))).
Definition extension p n:option(graph label nat):= match p,n with RadixOrdinaryCompare.K(RadixPositionPorts.Mem(RadixRAMTrie.New(RadixRAMTrie.Value _))),RadixOrdinaryCompare.K(RadixPositionPorts.C RadixPositionPorts.DNone)=>Some replace|_,_=>None end.
Definition table p n:=match n,p with K y,K x=>match RadixOrdinaryCompare.table x y with Some g=>Some(place K g)|None=>extension x y end
 |Erase,K(RadixOrdinaryCompare.K(RadixPositionPorts.Mem(RadixRAMTrie.Old x)))=>match RadixBackendStream.head_at x with Some(NetWords.Digit _)=>Some(equation(v 0)(er(v 1)(v 2)))|Some NetWords.E=>Some(equation(v 0)(v 1))|_=>None end|_,_=>None end.
Lemma from_compare p n g:RadixOrdinaryCompare.table p n=Some g->table(K p)(K n)=Some(place K g). Proof. intro E;unfold table;now rewrite E. Qed.
Lemma from_base p n g:RadixPositionPorts.table p n=Some g->table(base p)(base n)=Some(place base g).
Proof. intro E;pose proof(RadixOrdinaryCompare.parent p n)as H;rewrite E in H;cbn [option_map]in H;pose proof(@from_compare _ _ _ H)as G;now rewrite place_twice in G. Qed.
Definition checked p n g:=pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?12).
Definition valid p n g:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Lemma ok p n g:checked p n g=true->valid p n g.
Proof. unfold checked,valid;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le;intros [[[[[P N] F] B] A] S];repeat split;auto using conservation,internal_ok. Qed.
Lemma extra p n g:extension p n=Some g->valid(K p)(K n)g.
Proof. unfold extension;intro E;repeat match type of E with context[match ?s with _=>_ end]=>is_var s;destruct s;try discriminate end;injection E as <-;apply ok;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros[p|][n|]g E;try discriminate.
 - unfold table in E;destruct(RadixOrdinaryCompare.table p n)as[z|]eqn:R;[injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixOrdinaryCompare.signature R)|exact(extra _ _ E)].
 - unfold table in E;destruct p as[p|p];try discriminate;destruct p as[p|p|p];try discriminate;destruct p as[p|p];try discriminate;destruct(RadixBackendStream.head_at p)as[h|]eqn:Y;try discriminate;
 apply RadixBackendStream.known_data in Y;subst p;destruct h;try discriminate;injection E as <-;apply ok;reflexivity. Qed.
Definition word {U:Set} bs:=rename base(@RadixPositionScan.memword U bs).
Definition store {U:Set} t:=rename base(@RadixPositionScan.store U t).
Definition rows {U:Set} w z:=rename base(@RadixPositionScan.directory U w z).
Definition nativeword {U:Set} bs:=rename base(@RadixPositionScan.word U RadixPositionPorts.Dir bs).
Definition val_ {U:Set} a:=rename base(@RadixPositionScan.val_ U a).
Definition go {U:Set} w xs t(o:term label U):=equation(rows w xs)(node(cmd RadixPositionPorts.MapDir)[store t;o]).
Definition done_ {U:Set} w xs t(o:term label U):=equation(node(cmd RadixPositionPorts.DirBuilt)[store t;rows w xs])o.
Definition frame {U:Set} w z(o:term label U):=node(cmd RadixPositionPorts.DFrame)[nativeword(RadixPositionTable.raw_key w z);nativeword(digits w(snd z));o].
Lemma erase {U:Set} bs(x y:term label U):RadixBackendWire.path pos table(equation(word bs)(er x y))(S(length bs))(S(length bs))(equation x y).
Proof. induction bs;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|cbn[length];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHbs]]. Qed.
Lemma previous {U:Set} w z xs t(o:term RadixPositionPorts.label U):RadixRAMTrie.fits w t->exists d,
 RadixBackendWire.path RadixPositionPorts.pos RadixPositionPorts.table(RadixPositionScan.dbegin w(z::xs)t o)d d
 (equation(RadixPositionScan.val_(RadixRAMTrie.read(RadixPositionTable.raw_key w z)t))(RadixPositionPorts.c RadixPositionPorts.DNone[RadixPositionScan.store(RadixRAMTrie.write(RadixPositionTable.raw_key w z)(RadixPositionTable.raw_value w z)t);RadixPositionScan.directory w xs;RadixPositionScan.dframe w z o])) /\d<=9*w+12.
Proof. intro Fit;set(kont:=RadixPositionPorts.c RadixPositionPorts.DStored[RadixPositionScan.directory w xs;RadixPositionScan.dframe w z o]);
 assert(L:length(RadixPositionTable.raw_key w z)=w)by apply digits_length;assert(E:length(digits w(snd z))=w)by apply digits_length;
 pose proof(@RadixPositionScan.write U(RadixPositionTable.raw_key w z)t(RadixPositionTable.raw_value w z)kont ltac:(now rewrite L))as Put;unfold kont in Put.
 eexists;split;[RadixPositionScan.step1;eapply RadixBackendWire.link;[apply(@RadixPositionScan.copy U RadixPositionPorts.Dir(RadixPositionTable.raw_key w z)false)|];RadixPositionScan.step1;
 eapply RadixBackendWire.link;[apply(@RadixPositionScan.copy U RadixPositionPorts.Dir(digits w(snd z))true)|];RadixPositionScan.step1;eapply RadixBackendWire.link;[apply(@RadixPositionScan.copy U RadixPositionPorts.Dir(digits w(snd z))true)|];RadixPositionScan.step1;
 eapply RadixBackendWire.link;[exact Put|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|lia]. Qed.
Lemma native_ground {U V:Set} bs(f:U->term label V):sub_term f(@nativeword U bs)=nativeword bs.
Proof. induction bs;[reflexivity|change(node(base(RadixPositionPorts.Old(RadixPositionPorts.head(RadixPositionPorts.Bit RadixPositionPorts.Dir a))))[sub_term f(nativeword bs)]=node(base(RadixPositionPorts.Old(RadixPositionPorts.head(RadixPositionPorts.Bit RadixPositionPorts.Dir a))))[nativeword bs]);now rewrite IHbs]. Qed.
Lemma dir_ground {U V:Set} w xs(f:U->term label V):sub_term f(@rows U w xs)=rows w xs.
Proof. induction xs as[|[p k]xs IH];[reflexivity|unfold rows in *;cbn [RadixPositionScan.directory RadixPositionPorts.old rename sub_term map];pose proof(@native_ground U V)as G;unfold nativeword in G;now rewrite !G,IH]. Qed.
Lemma db_ground {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ base(fun X=>@RadixPositionScan.store X t));intros;apply RadixPositionScan.ground_store. Qed.
Lemma val_ground {U V:Set} t(f:U->term label V):sub_term f(@val_ U t)=val_ t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ base(fun X=>@RadixPositionScan.val_ X t));intros;apply RadixPositionScan.ground_value. Qed.
Definition sized w t:=forall key tag a b,length key=w->RadixRAMTrie.read key t=Some(tag,a,b)->length a+length b<=2*(w+2).
Lemma update w t z:RadixRAMTrie.fits w t->sized w t->sized w(RadixRAMTrie.write(RadixPositionTable.raw_key w z)(RadixPositionTable.raw_value w z)t).
Proof. intros Fit Size key tag a b L;assert(K:length(RadixPositionTable.raw_key w z)=w)by apply digits_length;rewrite RadixRAMTrie.read_write by(now rewrite K,L||now rewrite K);
 destruct(list_eq_dec Bool.bool_dec(RadixPositionTable.raw_key w z)key);[intro E;unfold RadixPositionTable.raw_value in E;injection E as <- <- <-;unfold RadixPositionTable.raw_pos;rewrite !length_app,!digits_length;cbn;lia|apply Size,L]. Qed.
Lemma empty_sized w:sized w RadixRAMTrie.Empty.
Proof. intros k s a b _;rewrite RadixRAMTrie.empty_read;discriminate. Qed.
Lemma insert {U:Set} w z xs t(o:term label U):RadixRAMTrie.fits w t->sized w t->exists d,
 RadixBackendWire.path pos table(go w(z::xs)t o)d d(go w xs(RadixRAMTrie.write(RadixPositionTable.raw_key w z)(RadixPositionTable.raw_value w z)t)(frame w z o)) /\ d<=11*w+19.
Proof. intros Fit Size;destruct(@previous unit w z xs t(var tt)Fit)as[d[P Cp]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ base(fun _:unit=>o)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)from_base _ _ _ _ P)as Run.
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>o)(rows w(z::xs)))(node(cmd RadixPositionPorts.MapDir)[sub_term(fun _:unit=>o)(store t);o]))d d
 (equation(sub_term(fun _:unit=>o)(val_(RadixRAMTrie.read(RadixPositionTable.raw_key w z)t)))(node(cmd RadixPositionPorts.DNone)[sub_term(fun _:unit=>o)(store(RadixRAMTrie.write(RadixPositionTable.raw_key w z)(RadixPositionTable.raw_value w z)t));sub_term(fun _:unit=>o)(rows w xs);node(cmd RadixPositionPorts.DFrame)[sub_term(fun _:unit=>o)(nativeword(RadixPositionTable.raw_key w z));sub_term(fun _:unit=>o)(nativeword(digits w(snd z)));o]])))in Run;
 rewrite !dir_ground,!db_ground,val_ground,!native_ground in Run;
 destruct(RadixRAMTrie.read(RadixPositionTable.raw_key w z)t)as[[[s a]b]|]eqn:Old.
 - specialize(Size _ _ _ _ (digits_length _ _)Old);exists(d+(1+(S(length a)+S(length b))));split;[eapply RadixBackendWire.link;[exact Run|];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;apply erase|lia].
 - exists(d+1);split;[eapply RadixBackendWire.link;[exact Run|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|lia]. Qed.
Theorem directory {U:Set} w xs:forall t(o:term label U),RadixRAMTrie.fits w t->sized w t->exists d,
 RadixBackendWire.path pos table(go w xs t o)d d(done_ w xs(RadixPositionTable.raw_fill w xs t)o) /\ d<=(11*w+20)*length xs+1.
Proof. induction xs as[|z xs IH];intros t o Fit Size;[exists 1;split;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|cbn;lia]|].
 destruct(@insert U w z xs t o Fit Size)as[a[P Cp]];assert(L:length(RadixPositionTable.raw_key w z)=w)by apply digits_length.
 pose proof(@RadixRAMTrie.update_shape (RadixPositionTable.raw_key w z)(RadixPositionTable.raw_value w z)t ltac:(now rewrite L))as N;rewrite L in N.
 destruct(IH _ (frame w z o)N(@update w t z Fit Size))as[b[Q Cq]];exists(a+(b+1));split;[eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[exact Q|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|cbn[length];nia]. Qed.
Print Assumptions directory.
