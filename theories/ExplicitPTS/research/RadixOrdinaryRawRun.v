From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryRawPorts.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryRecords RadixDepthForest RadixPositionTable RadixSpanBank RadixInternBank RadixRAMBuild RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Fixpoint source_word {U:Set}(span:bool)(bs:list bool):term label U:=match bs with []=>c(if span then SpanEnd else WordEnd)[]|b::tl=>c(if span then SpanBit b else WordBit b)[source_word span tl]end.
Definition dest {U:Set} bs:=rename Machine(@RadixRAMBuild.word U bs).
Definition rows {U:Set} xs:=rename Machine(@RadixRAMBuild.rows U xs).
Definition raw_db {U:Set} t:=rename Machine(@RadixRAMBuild.store U t).
Fixpoint words {U:Set} w xs:term label U:=match xs with []=>c Nil[]|z::zs=>c Cons[source_word false(RadixDepthForest.encoded w z);words w zs]end.
Fixpoint ranges {U:Set} xs:term label U:=match xs with []=>c RangesEnd[]|(p,e)::zs=>c Range[source_word true p;source_word true e;ranges zs]end.
Definition extra m:=match m with Scalar=>[false;false]|Operator=>[false;false;false;false]|Boundary=>[]end.
Definition converted m xs:=map(fillbit m)xs++extra m.
Definition boundary m:=match m with Boundary=>true|_=>false end.
Lemma word_cons {U:Set} b bs:@dest U(b::bs)=bit b(dest bs).
Proof. reflexivity. Qed.
Lemma row_cons {U:Set} t a e tl:@rows U((t,a,e)::tl)=k(RadixRAMBuild.ind(RadixBackendIndexed.New(RadixBackendIndexed.Row t)))[dest a;dest e;rows tl].
Proof. unfold rows;rewrite RadixRAMBuild.row_view;reflexivity. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma discard {U:Set} bs(o:term label U):RadixBackendWire.path pos table(equation(source_word true bs)(c Drop[o]))(1+length bs)(1+length bs)(equation(c Gone[])o).
Proof. induction bs;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHbs]]. Qed.
Lemma convert {U:Set} m bs:forall o:term label U,RadixBackendWire.path pos table(equation(source_word(boundary m)bs)(c(Convert m)[o]))(1+2*length bs)(1+2*length bs)(back(dest(converted m bs))o).
Proof. induction bs as[|b bs IH];intro o.
 - destruct m;fire.
 - replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia);eapply RadixBackendWire.link with(h:=equation(source_word(boundary m)bs)(c(Convert m)[c(Push(fillbit m b))[o]]));[destruct m;fire|];eapply RadixBackendWire.link;[apply IH|destruct m;fire]. Qed.
Definition case_of op:=match op with prod_tag=>Pi|lam_tag=>Lam|app_tag=>App end.
Definition kind_of tok:=match tok with rank_token _=>Rank|global_token _=>Global|index_token _=>Index|binary_token op=>case_of op end.
Definition sample f tok e:=RadixOrdinaryRecords.raw f tok e.
Definition choose {U:Set} w tok e xs rs(o:term label U):=equation(source_word false(RadixDepthForest.encoded w tok))(c Tag0[e;xs;rs;o]).
Definition chosen {U:Set} w tok e xs rs(o:term label U):=back(dest(digits(S(S w))(RadixOrdinaryRecords.payload tok)))(c(UseWord(kind_of tok))[e;xs;rs;o]).
Lemma scalar_converted w n:n<2^w->converted Scalar(digits w n)=digits(S(S w))n.
Proof. intro Fit;unfold converted;change (map(fun b:bool=>b)(digits w n)++[false;false]=digits(S(S w))n);rewrite map_id;now apply RadixPositionTable.numeric_pad. Qed.
Lemma zeros w:digits w 0=repeat false w.
Proof. induction w;[reflexivity|change(false::digits w 0=false::repeat false w);now rewrite IHw]. Qed.
Lemma op_converted w:2<=w->converted Operator(digits(w-2)0)=digits(S(S w))0.
Proof. intro W;unfold converted;rewrite !zeros;rewrite map_repeat;change(repeat false(w-2)++repeat false 4=repeat false(S(S w)));rewrite <-repeat_app;f_equal;lia. Qed.
Lemma scalar {U:Set} w a b n e xs rs(o:term label U):a&&b=false->n<2^w->let z:=RadixDepthForest.scalar_token a b n in exists d,
 RadixBackendWire.path pos table(choose w z e xs rs o)d d(chosen w z e xs rs o) /\ d<=2*w+3.
Proof. intros Not Size z;unfold choose,z;rewrite(@RadixDepthForest.tagged w a b n Not);unfold chosen;
 destruct a,b;try discriminate;cbn [RadixDepthForest.scalar_token kind_of RadixOrdinaryRecords.payload].
 all:eexists;split;[step1;step1;rewrite <-scalar_converted by exact Size;apply(@convert U Scalar)|rewrite digits_length;lia]. Qed.
Lemma operator {U:Set} w op e xs rs(o:term label U):2<=w->exists d,
 RadixBackendWire.path pos table(choose w(binary_token op)e xs rs o)d d(chosen w(binary_token op)e xs rs o) /\ d<=2*w+5.
Proof. intro W;unfold choose;rewrite RadixDepthForest.branch_word by exact W;unfold chosen;change(RadixOrdinaryRecords.payload(binary_token op))with 0;
 rewrite <-op_converted by exact W;destruct op. all:eexists;split;[do 4 step1;apply(@convert U Operator)|rewrite digits_length;lia]. Qed.
Lemma unpack {U:Set} w tok e xs rs(o:term label U):2<=w->token_word tok<2^(S(S w))->exists d,
 RadixBackendWire.path pos table(choose w tok e xs rs o)d d(chosen w tok e xs rs o) /\d<=2*w+5.
Proof. intros W Fit;destruct tok as[n|n|n|op];[pose proof(@scalar U w false false n e xs rs o eq_refl)|pose proof(@scalar U w true false n e xs rs o eq_refl)|pose proof(@scalar U w false true n e xs rs o eq_refl)|apply operator,W].
 all:assert(n<2^w)by(cbn[token_word Nat.pow]in Fit;lia);destruct(H H0)as[d[P C0]];exists d;split;[exact P|lia]. Qed.
Definition word_list {U:Set} w (zs:list(tree*nat)):=@words U w(map(fun z=>RadixOrdinaryRecords.token(fst z))zs).
Definition span_list {U:Set} f zs:=@ranges U(map(RadixSpanBank.interval_at f)zs).
Theorem zip_rows {U:Set} w zs:let f:=S(S w)in 2<=w->Forall(fun z=>token_word(RadixOrdinaryRecords.token(fst z))<2^f)zs->forall o:term label U,exists d,
 RadixBackendWire.path pos table(zip(word_list w zs)(span_list f zs)o)d d(out(rows(map(RadixOrdinaryRecords.entry f)zs))o)/\d<=(5*f+16)*length zs+2.
Proof. intros f Two Valid;induction Valid as[|[t j]zs Fit Valid IH];intro o.
 - exists 2;split;[eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|fire]|cbn;lia].
 - set(p:=digits f j);set(e:=digits f(j+ClosedTarget.size t));set(tok:=RadixOrdinaryRecords.token t);set(wd:=@word_list U w zs);set(sp:=@span_list U f zs);set(ev:=@source_word U true e).
   set(a:=digits f(RadixOrdinaryRecords.payload tok));set(ki:=kind_of tok);set(left:=@dest U a);set(right:=@dest U e).
   destruct(@unpack U w tok ev wd sp o Two Fit)as[h[Head Cp]];destruct(IH(c(Frame ki)[left;right;o]))as[d[Rest Cr]].
   eexists;split.
   + do 2 step1;eapply RadixBackendWire.link;[apply(@discard U p)|];step1;eapply RadixBackendWire.link;[exact Head|];step1;
     pose proof(@convert U Boundary e(c(UseEnd ki)[left;wd;sp;o]))as End;change(converted Boundary e)with(map(fun x:bool=>x)e++[])in End;rewrite map_id,app_nil_r in End;
     eapply RadixBackendWire.link;[exact End|];step1;eapply RadixBackendWire.link;[exact Rest|].
     change(map(RadixOrdinaryRecords.entry f)((t,j)::zs))with(RadixOrdinaryRecords.raw f tok e::map(RadixOrdinaryRecords.entry f)zs);unfold RadixOrdinaryRecords.raw;rewrite row_cons;destruct tok as[| | |op];try destruct op;fire.
   + unfold p,e in *;rewrite !digits_length;cbn[length];fold f in Cp;unfold f in *;nia. Qed.
Lemma forest_words ts:forall p,map(fun z=>RadixOrdinaryRecords.token(fst z))(RadixSpanBank.sites p ts)=RadixInternBank.source ts.
Proof. assert(Head:forall t i,map(fun z=>RadixOrdinaryRecords.token(fst z))(OccurrenceViews.roots t i)=prefix t).
 { induction t;intro i0;try reflexivity;cbn [OccurrenceViews.roots prefix map fst RadixOrdinaryRecords.token];now rewrite map_app,IHt1,IHt2. }
 induction ts;intro p;[reflexivity|]. change(map(fun z=>RadixOrdinaryRecords.token(fst z))(OccurrenceViews.roots a p++RadixSpanBank.sites(p+ClosedTarget.size a)ts)=prefix a++RadixInternBank.source ts);now rewrite map_app,Head,IHts. Qed.
Definition raw_input {U:Set} w ts(o:term label U):=let f:=S(S w)in zip(words w(RadixInternBank.source ts))(span_list f(RadixSpanBank.sites 0 ts))(c Build[source_word true(digits f 0);o]).
Definition raw_output {U:Set} t next(o:term label U):=equation(k(RadixRAMBuild.New RadixRAMBuild.Built)[raw_db t;dest next])o.
Lemma db_word_g {U V:Set} bs(f:U->term label V):sub_term f(@dest U bs)=dest bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term f(dest bs))=bit a(dest bs));now rewrite IHbs]. Qed.
Lemma db_rows_g {U V:Set} xs(f:U->term label V):sub_term f(@rows U xs)=rows xs.
Proof. induction xs as[|[[s a]e]xs IH];[reflexivity|rewrite !row_cons;cbn[k sub_term map];now rewrite !db_word_g,IH]. Qed.
Lemma db_store_g {U V:Set} t(f:U->term label V):sub_term f(@raw_db U t)=raw_db t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ Machine(fun X=>@RadixRAMBuild.store X t));intros;apply RadixRAMBuild.sub_store. Qed.
Theorem raw_directory {U:Set} w ts(o:term label U):let f:=S(S w)in let records:=RadixOrdinaryRecords.bank f ts in
 2<=w->Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts)->length(RadixInternBank.source ts)<2^f->
 exists m k d,RadixRAMBuild.registered f records m /\length k=f /\number k=length records /\
 RadixBackendWire.path pos table(raw_input w ts o)d d(raw_output m k o) /\ d<=length records*(12*f+26)+2*f+7.
Proof. intros f records Two Safe Fit;set(zs:=RadixSpanBank.sites 0 ts);set(z:=digits f 0);
 assert(L:length records=length(RadixInternBank.source ts))by(unfold records,RadixOrdinaryRecords.bank;rewrite length_map;apply RadixPositionTable.token_count).
 assert(All:Forall(fun z=>token_word(RadixOrdinaryRecords.token(fst z))<2^f)zs)by(rewrite <-(forest_words ts 0),Forall_map in Safe;exact Safe).
 destruct(@zip_rows U w zs Two All(c Build[source_word true z;o]))as[d[Zip Cz]];unfold word_list in Zip;unfold zs at 1 in Zip;rewrite forest_words in Zip;fold records zs f in Zip.
 destruct(@RadixRAMBuild.build unit f records [] z RadixRAMTrie.Empty(var tt)(@RadixRAMBuild.empty_index f)(digits_length _ _)
 ltac:(unfold z;rewrite digits_number;[reflexivity|pose proof(Nat.pow_nonzero 2 f ltac:(lia));lia]) ltac:(cbn[length];lia))as[m[k1[h[Build0[DB[W[K Cf]]]]]]].
 pose proof(@RadixOrdinaryLift.active _ _ _ _ Machine(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)(fun p n g H=>eq_trans(native p n)(f_equal(option_map(place Machine))H)) _ _ _ _ Build0)as P.
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>o)(rows records))(k(RadixRAMBuild.New RadixRAMBuild.Loop)[sub_term(fun _:unit=>o)(dest z);raw_db RadixRAMTrie.Empty;o]))h h
 (equation(k(RadixRAMBuild.New RadixRAMBuild.Built)[sub_term(fun _:unit=>o)(raw_db m);sub_term(fun _:unit=>o)(dest k1)])o))in P;rewrite db_rows_g,!db_word_g,db_store_g in P;
 pose proof(@convert U Boundary z(c OpenRows[rows records;o]))as Make;change(converted Boundary z)with(map(fun x:bool=>x)z++[])in Make;rewrite map_id,app_nil_r in Make;
 exists m,k1,(d+(1+((1+2*length z)+(1+h))));split;[exact DB|];split;[exact W|];split;[exact K|];split.
 - eapply RadixBackendWire.link;[exact Zip|];step1;eapply RadixBackendWire.link;[exact Make|];step1;exact P.
 - assert(length zs=length records)by(unfold records,RadixOrdinaryRecords.bank,zs;now rewrite length_map);unfold z;rewrite digits_length;fold f in Cz;nia. Qed.
Print Assumptions raw_directory.
