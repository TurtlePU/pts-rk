From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Framing RAMPlacement Intervals Streaming CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryReduce RadixOrdinaryReduceRun.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryMaterialRun RadixOrdinaryLift RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMCursor RadixRAMBuild RadixBackendIndexed RadixBackendWire RadixOrdinaryRecords RadixOrdinaryGuardMath.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition sj s:=native(RadixRAMContract.Old s).
Definition pj s:=sj(RadixRAMSubstitute.Old s).
Lemma subrules p n:table(sj p)(sj n)=option_map(place sj)(RadixRAMSubstitute.table p n).
Proof. unfold sj;rewrite contract,RadixRAMContract.inherited;destruct(RadixRAMSubstitute.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma prerules p n:table(pj p)(pj n)=option_map(place pj)(RadixRAMPrefix.table p n).
Proof. unfold pj;rewrite subrules,RadixRAMSubstitute.inherited;destruct(RadixRAMPrefix.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma pw {U V:Set} j(f:U->term label V):sub_term f(rename pj(@RadixRAMPrefix.word U j))=word j.
Proof. induction j as[|a j IH];[reflexivity|change(node(K(RadixOrdinaryMaterial.hnd(NetWords.Digit a)))[sub_term f(rename pj(RadixRAMPrefix.word j))]=node(K(RadixOrdinaryMaterial.hnd(NetWords.Digit a)))[word j]);now rewrite IH]. Qed.
Lemma pcells {U V:Set} xs(f:U->term label V):sub_term f(rename pj(@RadixRAMPrefix.entries U xs))=cells xs.
Proof. induction xs as[|[[s a]d]xs IH];[reflexivity|cbn[RadixRAMPrefix.entries rename sub_term map];rewrite !pw,IH;reflexivity]. Qed.
Lemma plain_prefix x:forall k,map fst(Streaming.annotate k x)=Intervals.prefix x.
Proof. induction x;intros;cbn [Streaming.annotate Intervals.prefix map fst];try reflexivity;now rewrite map_app,IHx1,IHx2. Qed.
Definition done_prefix {U:Set} bit l r j(o:term label U):=equation(node(pre(RadixRAMPrefix.Done bit))[l;r;j])o.
Lemma prefix_fields {U:Set} w l r j x y(o:term label U):Forall(RadixBackendIndexed.uniform w)l->Forall(RadixBackendIndexed.uniform w)r->length j=w->
 map RadixRAMCursor.observe l=Streaming.annotate 0 x->map RadixRAMCursor.observe r=Streaming.annotate 0 y->
 exists bit rest d,RadixBackendWire.path pos table(prefix_run(cells l)(cells r)(word j)o)d d(done_prefix bit(cells l)(cells rest)(word j)o) /\
 (bit&&RadixRAMSubstitute.emptyb rest=true <->ClosedTarget.lift(number j)0 x=y) /\Forall(RadixBackendIndexed.uniform w)rest /\length rest<=length r /\d<=(length r+1)*(20*w+34).
Proof. intros L R W X Y;set(z:=RadixRAMPrefix.shifted j l);destruct(RadixRAMPrefix.strip z r)as[b es]eqn:E;
 pose proof(@RadixRAMPrefix.prefix unit w l L r j(var tt)R W)as Step;change (let '(ok,rest):=RadixRAMPrefix.strip z r in exists n,RadixBackendWire.path RadixRAMPrefix.pos RadixRAMPrefix.table(RadixRAMPrefix.run(RadixRAMPrefix.entries l)(RadixRAMPrefix.entries r)(RadixRAMPrefix.word j)(var tt))n n(RadixRAMPrefix.done ok(RadixRAMPrefix.entries l)(RadixRAMPrefix.entries rest)(RadixRAMPrefix.word j)(var tt)) /\ n<=(length r-length rest+1)*(20*w+34))in Step;rewrite E in Step;destruct Step as[d[P Cst]];
 pose proof(@RadixBackendWire.transferred _ _ _ _ pj(fun _:unit=>o)RadixRAMPrefix.pos pos RadixRAMPrefix.table table(fun _=>eq_refl)prerules _ _ _ _ P)as Run;
 unfold graft,RadixRAMPrefix.run,RadixRAMPrefix.done in Run;cbn[place sub_graph rename sub_term map]in Run;rewrite !pcells,!pw in Run;
 pose proof(@RadixRAMSubstitute.remaining (RadixBackendIndexed.uniform w)z r R)as F;pose proof(RadixRAMPrefix.strip_size z r)as S;rewrite E in F,S;cbn[snd]in F,S;
 exists b,es,d;split;[exact Run|];split;[|split;[exact F|split;[exact S|nia]]].
 rewrite (@RadixRAMSubstitute.exact_strip z r b es E);unfold z,RadixRAMPrefix.shifted,RadixRAMPrefix.payload;
 rewrite <-(map_map RadixRAMCursor.observe (Streaming.lifted(number j)) l),<-(map_map RadixRAMCursor.observe fst r),X,Y,Streaming.lifted_prefix,plain_prefix;
 split;[apply Intervals.prefix_inj|now intros ->]. Qed.
Definition checked {U:Set} bit l rest j t(o:term label U):=equation(node(sub(RadixRAMSubstitute.Verdict bit))[cells l;nilb;cells rest;word j])(cleanup(store t)o).
Lemma finish_prefix {U:Set} b l es j t(o:term label U):
 RadixBackendWire.path pos table(done_prefix b(cells l)(cells es)(word j)(c DonePrefix[store t;o]))3 3(checked(b&&RadixRAMSubstitute.emptyb es)l es j t o).
Proof. eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];destruct es as[|[[s a]d]tl],b;fire. Qed.
Lemma clean_prefix {U:Set} w b l es j t(o:term label U):Forall(RadixBackendIndexed.uniform w)l->Forall(RadixBackendIndexed.uniform w)es->length j=w->
 exists d,RadixBackendWire.path pos table(checked b l es j t o)d d(verdict b(store t)o) /\d<=(length l+length es)*(2*w+6)+w+9.
Proof. intros L E J;destruct(@RadixRAMContract.cleanup unit w b l [] es j(RadixRAMContract.store t)(var tt)L(Forall_nil _)E J)as[d[P Cst]];
 pose proof(@RadixBackendWire.transferred _ _ _ _ native(fun _:unit=>o)RadixRAMContract.pos pos RadixRAMContract.table table(fun _=>eq_refl)contract _ _ _ _ P)as Run;
 unfold graft,RadixRAMContract.out in Run;cbn[place sub_graph rename sub_term map]in Run;rewrite !native_word,!native_cells,!native_store in Run;
 exists d;split;[exact Run|cbn[length]in Cst;now rewrite Nat.add_0_r in Cst]. Qed.
Theorem shift_recipes {U:Set} w rs t a b x y j(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs+1<2^w->0<w->length j=w->
 RadixOrdinaryMaterialRun.describes w rs a x->RadixOrdinaryMaterialRun.describes w rs b y->
 exists yes d,RadixBackendWire.path pos table(shift(store t)(packet a)(packet b)(word j)o)d d(verdict yes(store t)o) /\
 (yes=true<->ClosedTarget.lift(number j)0 x=y) /\d<=(ClosedTarget.size x+ClosedTarget.size y+3)*(62*w+109).
Proof. intros Reg Width Cap Wp J X Y;
 destruct(@read_recipe U w rs t a x(c Shift[packet b;word j;o])Reg Width Cap Wp X)as(es&n&P&D&F&L&Cp);
 destruct(@read_recipe U w rs t b y(c Prefix[cells es;word j;o])Reg Width Cap Wp Y)as(vs&h&Q&E&V&M&Cq);
 destruct(@prefix_fields U w es vs j x y(c DonePrefix[store t;o])F V J D E)as(bit&rest&k&S&Law&G&Size&Cs);
 set(yes:=bit&&RadixRAMSubstitute.emptyb rest);destruct(@clean_prefix U w yes es rest j t o F G J)as[d[Clean Ch]];
 exists yes,(n+(1+(h+(1+(k+(3+d))))));split.
 - eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link;[apply finish_prefix|exact Clean].
 - split;[exact Law|rewrite L in Ch;rewrite M in Cs,Size;nia]. Qed.
Print Assumptions shift_recipes.
