From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetWords NetBits NetFrontRates NetBitVerdict NetPortDiscipline RecordCodec Serial RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeEndpoint RadixRAMTreeHost RadixRAMTreeWire RadixRAMTreeSerial RadixRAMTreeSpace RadixRAMTreeSolve RadixRAMTreeIngress RadixRAMTreeSocket RadixRAMTreeBoolean RadixRAMTreeNames RadixOrdinaryLift RadixPositiveSpace RadixSerial.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** A tree certificate has a single live request throughout each check.
    The initial graph has one caller wire.  Its finite rule-size bound
    charges garbage collection to the graph actually reached along the
    same execution.  The final answer is one nullary Boolean on that wire. *)
Definition cap c:=Nat.max(Nat.max 32(Nat.max(12+c)20))32.
Definition front_rate c:=16*2200+4000*c.
Definition input_size c:=c+8.
Definition pre_rate c:=25*(c+4)+2*(input_size c+cap c*front_rate c)+3.
Definition use_rate c:=(2827+(100*100+3002)*9+4)*(c+4).
Definition path_rate c:=front_rate c+pre_rate c+use_rate c.
Definition rate c:=path_rate c+2+2*(input_size c+cap c*path_rate c)+2.
Definition entry c bs {A:Set}(o:term RadixRAMTreeEndpoint.label A):=graft RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)(RadixRAMTreeSpace.input c bs).
Definition early:=@equation RadixRAMTreeHost.label unit(node(RadixRAMTreeEndpoint.native RadixRAMTreeEndpoint.RawEnd)[])(var tt).
Lemma promoted c(g:graph RadixRAMTreeSerial.host unit)n d h:RadixBackendWire.path RadixRAMTreeSerial.positive(RadixRAMTreeSerial.rules c)g n d h->RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)(place RadixRAMTreeHost.read g)n d(place RadixRAMTreeHost.read h).
Proof. intro Run;pose proof(@RadixOrdinaryLift.active _ _ unit unit RadixRAMTreeHost.read var RadixRAMTreeSerial.positive RadixRAMTreeHost.pos(RadixRAMTreeSerial.rules c)(RadixRAMTreeHost.table c)RadixRAMTreeHost.input_pol(RadixRAMTreeHost.serial_hit c)_ _ _ _ Run)as R;unfold graft in R;now rewrite !graph_id in R. Qed.
Lemma surface c {A:Set}(o:term RadixRAMTreeEndpoint.label A) g n h:RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)g n n h->RadixBackendWire.path RadixRAMTreeEndpoint.pos(RadixRAMTreeEndpoint.table c)(graft RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)g)n n(graft RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)h).
Proof. apply(@RadixBackendWire.transferred _ _ _ _ RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)RadixRAMTreeHost.pos RadixRAMTreeEndpoint.pos(RadixRAMTreeHost.table c)(RadixRAMTreeEndpoint.table c)(fun _=>eq_refl)(RadixRAMTreeEndpoint.older c)). Qed.
Lemma cost c ws:0<c->Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws->let q:=length ws in let w:=NetBits.width c q in (q+1)*(w+1)<=(c+4)*(length(concat ws)+2).
Proof. intros C U q w;pose proof(length_uniform _ ws U)as L;fold q w in L;assert(P0:0<w)by(unfold w,NetBits.width;pose proof(exponent_pos q);nia). destruct q as[|q];[assert(w=c)by(unfold w,NetBits.width,exponent;change(c*1=c);lia);nia|nia]. Qed.
Lemma early_result c {A:Set}(o:term RadixRAMTreeEndpoint.label A):RadixBackendWire.path RadixRAMTreeEndpoint.pos(RadixRAMTreeEndpoint.table c)(graft RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)early)1 1(RadixRAMTreeEndpoint.answer false o).
Proof. apply RadixRAMTreeEndpoint.false_raw. Qed.
Lemma converted c {A:Set} b(o:term RadixRAMTreeEndpoint.label A):let n:=if b:bool then 2 else 1 in RadixBackendWire.path RadixRAMTreeEndpoint.pos(RadixRAMTreeEndpoint.table c)(graft RadixRAMTreeEndpoint.Old(fun _:unit=>RadixRAMTreeEndpoint.out o)(RadixRAMTreeSocket.answer b(var tt)))n n(RadixRAMTreeEndpoint.answer b o).
Proof. intros n;destruct b;[exact(@RadixRAMTreeEndpoint.returned c A true o)|exact(@RadixRAMTreeEndpoint.returned c A false o)]. Qed.
Lemma invalid c bs:2<=c->(forall q,length bs<>Serial.bits c q)->RadixSerial.decide true c bs=false.
Proof. intros C Len;destruct(RadixSerial.decide true c bs)eqn:OK;[|reflexivity];apply RadixSerial.serial_decision in OK as[ws[<- [Width Accept]]];[|exact C];apply False_rect;eapply(Len(length ws));exact(length_uniform _ ws Width). Qed.
Lemma storage_rate cap factor initial front cells source d heap i n:
  1<=n->cells<=factor*n->source<=initial*n->d<=front*n->heap<=source+cap*d->i<=25*cells+2*heap+3->
  i<=(25*factor+2*(initial+cap*front)+3)*n.
Proof. intros One Cells Source D Heap I;pose proof(Nat.mul_le_mono_l _ _ cap D)as Grow;nia. Qed.
Lemma run_rate price cells factor n d:cells<=factor*n->d<=price*cells->d<=(price*factor)*n.
Proof. intros Cells Work;eapply Nat.le_trans;[exact Work|rewrite <-Nat.mul_assoc;apply Nat.mul_le_mono_l,Cells]. Qed.
Lemma plus_rate a b c n d i r:d<=a*n->i<=b*n->r<=c*n->d+(i+r)<=(a+b+c)*n.
Proof. intros;rewrite !Nat.mul_add_distr_r;lia. Qed.
Lemma final_rate cap initial rate_ path heap source d z n:1<=n->d<=2->source<=initial*n->path<=rate_*n->heap<=source+cap*path->z<=2+2*heap->
 path+(z+d)<=(rate_+2+2*(initial+cap*rate_)+2)*n.
Proof. intros One Small Base Computed Peak Z;pose proof(Nat.mul_le_mono_l _ _ cap Computed)as Grow;nia. Qed.
Theorem raw {A:Set} c bs(o:term RadixRAMTreeEndpoint.label A):2<=c->exists n,RadixBackendWire.path RadixRAMTreeEndpoint.pos(RadixRAMTreeEndpoint.table c)(entry c bs o)n n(RadixRAMTreeEndpoint.answer(RadixSerial.decide true c bs)o)/\n<=rate c*(length bs+2).
Proof.
 intros C;destruct(@RadixRAMTreeWire.raw c bs ltac:(lia))as[g[d[Run[Outcome Front]]]];fold(front_rate c)in Front.
 pose proof(@promoted c _ _ _ _ Run)as Go;fold(RadixRAMTreeSpace.input c bs)in Go;destruct(RadixRAMTreeSpace.sized c bs)as[Legal Mass].
 assert(Size:size(RadixRAMTreeSpace.input c bs)<=input_size c*(length bs+2))by(unfold input_size;nia).
 assert(Mono:front_rate c+1<=rate c)by(unfold rate,path_rate;lia).
 destruct Outcome as[[ws[Back[Wide[t[y[G[Ord[Rg Words]]]]]]]]|[Impossible G]].
 - subst g;set(q:=length ws)in *;set(w:=NetBits.width c q)in *.
   assert(Exact:RadixSerial.decide true c bs=RadixRAMTreeBoolean.accept ws)by(rewrite <-Back;exact(@RadixSerial.complete_word_stream true c ws ltac:(lia)Wide)).
   assert(Room:q<2^w)by(pose proof(ex_bound q)as[_ U];unfold w,NetBits.width;assert(exponent q<=c*exponent q)by nia;eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia).
   pose proof(@cost c ws ltac:(lia)Wide)as Factor;fold q w in Factor;rewrite Back in Factor.
   unfold RadixRAMTreeNames.ordinary in Ord;destruct(RadixBackendScope.accepted true ws)eqn:Sc.
   + destruct Ord as(cl&x&m&rows&rr&ids&db&next&Dec&Logic&Width&Intern&Links&Faith&Names&Reg&Nx&End&->).
     set(f:=RadixRAMPreparedFacts.generated_file cl)in *;set(k:=S(S(S w)))in *;set(mark:=length(TreeEncoding.forward(RAMCode.declarations(RAMCode.local_claim cl))))in *.
     rewrite !place_twice in Go;change(RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)(RadixRAMTreeSpace.input c bs)d d(RadixRAMTreeIngress.source k mark t x f m rows rr db next))in Go.
     pose proof(@RadixPositiveSpace.wire_size RadixRAMTreeHost.label RadixRAMTreeHost.pos RadixRAMTreeHost.aux(RadixRAMTreeHost.table c)(cap c)(RadixRAMTreeHost.signature c)unit _ _ _ _ Go Legal)as Stored.
     destruct(@RadixRAMTreeIngress.handoff c w ws t mark x f m rows rr db next Wide Rg Words)as[i[Pass PC]].
     destruct(@RadixRAMTreeSolve.evaluated c w ws t cl x m rows rr ids db next Room Wide Rg Words Sc Dec Logic Width Intern Links Faith Names Reg Nx End)as[mid[r[Checks[RC[z[Free ZC]]]]]].
     pose proof(RadixBackendWire.link Go(RadixBackendWire.link Pass Checks))as Check;pose proof(@RadixPositiveSpace.wire_size RadixRAMTreeHost.label RadixRAMTreeHost.pos RadixRAMTreeHost.aux(RadixRAMTreeHost.table c)(cap c)(RadixRAMTreeHost.signature c)unit _ _ _ _ Check Legal)as Cell.
     set(tail:=if RadixRAMTreeBoolean.accept ws then 2 else 1);assert(Small:tail<=2)by(unfold tail;destruct(RadixRAMTreeBoolean.accept ws);lia).
     exists((d+(i+r))+(z+tail));split.
     * rewrite Exact;eapply RadixBackendWire.link;[apply surface,Check|];eapply RadixBackendWire.link;[apply surface,Free|apply converted].
     * fold q in PC,RC;assert(I0:i<=pre_rate c*(length bs+2)).
       { unfold pre_rate. eapply(@storage_rate (cap c)(c+4)(input_size c)(front_rate c)((q+1)*(w+1))(size(RadixRAMTreeSpace.input c bs))d(size(RadixRAMTreeIngress.source k mark t x f m rows rr db next))i(length bs+2));try assumption;[lia|now rewrite Nat.mul_assoc]. }
       assert(R0:r<=use_rate c*(length bs+2)).
       { unfold use_rate;unfold RadixRAMTreeSolve.budget in RC. apply(@run_rate (2827+(100*100+3002)*9+4)((q+1)*(w+1))(c+4)(length bs+2)r);[exact Factor|now rewrite Nat.mul_assoc]. }
       assert(K:d+(i+r)<=path_rate c*(length bs+2))by(apply plus_rate;assumption).
       unfold rate;eapply(@final_rate (cap c)(input_size c)(path_rate c)(d+(i+r))(size mid)(size(RadixRAMTreeSpace.input c bs))tail z(length bs+2));try assumption;lia.
   + subst y;change(RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)(RadixRAMTreeSpace.input c bs)d d early)in Go;rewrite Exact,(@RadixRAMTreeBoolean.bad ws Sc).
     exists(d+1);split;[eapply RadixBackendWire.link;[apply surface,Go|apply early_result]|nia].
 - rewrite G in Go;change(RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table c)(RadixRAMTreeSpace.input c bs)d d early)in Go;rewrite(@invalid c bs C Impossible);exists(d+1);split;[eapply RadixBackendWire.link;[apply surface,Go|apply early_result]|nia].
Qed.
Print Assumptions raw.
