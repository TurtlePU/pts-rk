From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Framing RAMPlacement Intervals Streaming CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryReduce.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryMaterialRun RadixOrdinaryLift RadixRAMContract RadixRAMCursor RadixRAMBuild RadixBackendIndexed RadixBackendWire RadixOrdinaryRecords RadixOrdinaryGuardMath.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition packet {U:Set} d:=rename K(@RadixOrdinaryMaterialRun.packet U d).
Lemma word_g {U V:Set} bs(f:U->term label V):sub_term f(@word U bs)=word bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryMaterial.word X bs));intros;apply RadixOrdinaryMaterialRun.word_g. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryMaterial.store X t));intros;apply RadixOrdinaryMaterialRun.store_g. Qed.
Lemma cells_g {U V:Set} xs(f:U->term label V):sub_term f(@cells U xs)=cells xs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryMaterial.cells X xs));intros;apply RadixOrdinaryMaterialRun.data_g. Qed.
Lemma packet_g {U V:Set} d(f:U->term label V):sub_term f(@packet U d)=packet d.
Proof. destruct d as[p|p q|p];cbn[packet RadixOrdinaryMaterialRun.packet RadixOrdinaryMaterial.leafg RadixOrdinaryMaterial.productg RadixOrdinaryMaterial.marker RadixOrdinaryMaterial.c rename sub_term map];pose proof(@word_g U V)as G;unfold word in G;now rewrite !G. Qed.
Definition done_ {U:Set} t es(o:term label U):=equation(node rows[store t;cells es])o.
Lemma read_recipe {U:Set} w rs t a x(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs+1<2^w->0<w->RadixOrdinaryMaterialRun.describes w rs a x->
 exists es d,RadixBackendWire.path pos table(make(store t)(packet a)o)d d(done_ t es o) /\map RadixRAMCursor.observe es=Streaming.annotate 0 x /\Forall(RadixBackendIndexed.uniform w)es /\length es=ClosedTarget.size x /\d<=(ClosedTarget.size x+1)*(38*w+64).
Proof. intros Reg Width Cap Wp Desc;destruct(@RadixOrdinaryMaterialRun.materialize unit w rs t a x(var tt)Reg Width Cap Wp Desc)as(es&d&P&D&F&N&Cst);
 pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>o)RadixOrdinaryMaterial.pos pos RadixOrdinaryMaterial.table table(fun _=>eq_refl)older _ _ _ _ P)as Run;
 change(RadixBackendWire.path pos table(make(sub_term(fun _:unit=>o)(store t))(sub_term(fun _:unit=>o)(packet a))o)d d(equation(node rows[sub_term(fun _:unit=>o)(store t);sub_term(fun _:unit=>o)(cells es)])o))in Run;
 rewrite !store_g,packet_g,cells_g in Run;exists es,d;auto. Qed.
Lemma native_word {U V:Set} bs(f:U->term label V):sub_term f(rename native(@RadixRAMContract.word U bs))=word bs.
Proof. unfold native;rewrite <-rename_twice;apply word_g. Qed.
Lemma native_store {U V:Set} t(f:U->term label V):sub_term f(rename native(@RadixRAMContract.store U t))=store t.
Proof. unfold native;rewrite <-rename_twice;apply store_g. Qed.
Lemma native_cells {U V:Set} es(f:U->term label V):sub_term f(rename native(@RadixRAMContract.entries U es))=cells es.
Proof. unfold native;rewrite <-rename_twice;apply cells_g. Qed.
Lemma beta_buffers {U:Set} w t xs arg ys b v target(o:term label U):Forall(RadixBackendIndexed.uniform w)xs->Forall(RadixBackendIndexed.uniform w)arg->Forall(RadixBackendIndexed.uniform w)ys->
 map RadixRAMCursor.observe xs=Streaming.annotate 0 b->map RadixRAMCursor.observe arg=Streaming.annotate 0 v->map RadixRAMCursor.observe ys=Streaming.annotate 0 target->
 exists yes d,RadixBackendWire.path pos table(beta_run(store t)(cells xs)(cells arg)(cells ys)(word(RadixRAMContract.zero w))o)d d(verdict yes(store t)o) /\
 (yes=true<->ClosedTarget.substitute 0 v b=target) /\d<=(length xs+length arg+length ys+1)*(42*w+85).
Proof. intros X V Y Tx Tv Ty;set(rest:=node(RadixRAMContract.New RadixRAMContract.Finish)[@RadixRAMContract.store unit t;var tt]);
 destruct(@RadixRAMContract.compare_buffer unit w xs arg ys b v target rest X V Y Tx Tv Ty)as[yes[z[d[P[Law[F[Length Cst]]]]]]];
 destruct(@RadixRAMContract.cleanup unit w yes xs arg z(RadixRAMContract.zero w)(RadixRAMContract.store t)(var tt)X V F(repeat_length _ _))as[h[Clean Ch]];
 pose proof(@RadixBackendWire.link _ _ RadixRAMContract.pos RadixRAMContract.table _ _ _ _ P _ _ _ Clean)as Joined;
 pose proof(@RadixBackendWire.transferred _ _ _ _ native(fun _:unit=>o)RadixRAMContract.pos pos RadixRAMContract.table table(fun _=>eq_refl)contract _ _ _ _ Joined)as Run;
 unfold graft,RadixRAMContract.body,RadixRAMContract.out,rest in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !native_word,!native_cells,!native_store in Run;
 exists yes,(d+h);split;[exact Run|];split;[exact Law|];nia. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Theorem beta_recipes {U:Set} w rs t a b d x y z(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs+1<2^w->0<w->
 RadixOrdinaryMaterialRun.describes w rs a x->RadixOrdinaryMaterialRun.describes w rs b y->RadixOrdinaryMaterialRun.describes w rs d z->
 exists yes n,RadixBackendWire.path pos table(leafbeta(store t)(packet a)(packet b)(packet d)(word(RadixRAMContract.zero w))o)n n(verdict yes(store t)o) /\
 (yes=true<->ClosedTarget.substitute 0 y x=z) /\n<=(ClosedTarget.size x+ClosedTarget.size y+ClosedTarget.size z+4)*(81*w+151).
Proof. intros Reg Width Cap Wp X Y Z;set(zero:=@word U(RadixRAMContract.zero w));
 destruct(@read_recipe U w rs t a x(c Arg[packet b;packet d;zero;o])Reg Width Cap Wp X)as(es&n&P&D&F&L&Cp);
 destruct(@read_recipe U w rs t b y(c Target[cells es;packet d;zero;o])Reg Width Cap Wp Y)as(vs&h&Q&E&V&J&Cq);
 destruct(@read_recipe U w rs t d z(c Beta[cells es;cells vs;zero;o])Reg Width Cap Wp Z)as(ds&k&S&T&G&M&Cs);
 destruct(@beta_buffers U w t es vs ds x y z o F V G D E T)as[yes[r[B[Law Cb]]]];exists yes,(n+(1+(h+(1+(k+(1+r))))));split.
 - eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link;[fire|exact B].
 - split;[exact Law|rewrite L,J,M in Cb;nia]. Qed.
Print Assumptions beta_recipes.
