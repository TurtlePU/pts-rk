From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixMasterFeed.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasStream RadixAtlasWidth RadixSerialGauge RadixBackendWire RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Header.
Variable b:nat.
Local Notation lab:=(label b).
Local Notation emit:=(@Native b).
Local Notation wire:=(RadixBackendWire.path (@pos b)(@table b)).
Definition froms s:=@Front b(src s).
Definition tos s:=emit(Data s).
Definition original {A:Set} bs:term lab A:=rename (@gg b)(RadixSerialGauge.word b bs).
Definition blank {A:Set} n:term lab A:=rename froms(RadixPorts.bits(repeat false n)).
Definition value {A:Set} f x:term lab A:=rename froms(RadixPorts.bits(digits f x)).
Definition native_word {A:Set} bs:term lab A:=rename tos(RadixPorts.bits bs).
Definition from_atlas {A:Set} f vs:term lab A:=rename froms(RadixScatterNextAtlasStream.atlas_wire f vs).
Definition to_atlas {A:Set} f vs:term lab A:=rename tos(RadixScatterNextAtlasStream.atlas_wire f vs).
Definition receive {A:Set} f vs bs pin (dirs ix zero ceil words mark a lim saved:term lab A):=
 equation(node(@Front b(RadixSerialCatalogPorts.Back(RadixAtlasPorts.Forest(RadixForestPorts.C RadixForestPorts.Done))))
 [from_atlas f vs;dirs;ix;value f(S pin);zero;ceil])
 (node(@Front b(RadixSerialCatalogPorts.Back(RadixAtlasPorts.C RadixAtlasPorts.Park)))[words;mark;a;lim;original bs;saved]).
Definition kept {A:Set}(dirs ix zero ceil words mark a lim saved:term lab A):=c Held[dirs;ix;zero;ceil;words;mark;a;lim;saved].
Definition launched {A:Set} f vs pin ww(fg rg orig saved:term lab A):=
 equation(pair(to_atlas f vs)(pair(native_word(digits f(S pin)))(native_word ww)))
 (node(emit Distribute)[node(emit Compile)[c Run[fg;rg;orig;saved]]]).
Lemma transfer {S X Y:Set}(j:S->lab)(sub:X->term lab Y)(sp:S->bool)(rules:S->S->option(graph S nat)):
 (forall s,pos(j s)=sp s)->(forall p n h,rules p n=Some h->table(j p)(j n)=Some(place j h))->
 forall g d v h,RadixBackendWire.path sp rules g d v h->wire(graft j sub g)d v(graft j sub h).
Proof. intros Pol Hit g d v h P;induction P;[constructor|];eapply RadixBackendWire.step;[|exact IHP];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j sp (@pos b) rules (@table b) Pol Hit X Y sub _ _ _ H). Qed.
Definition image_ {S X Y:Set}(j:S->lab)(sub:X->term lab Y)(t:term S X):=sub_term sub(rename j t).
Lemma word_image {S X Y:Set}(i:RadixPorts.symbol->S)(j:S->lab)(sub:X->term lab Y)bs:
 image_ j sub(rename i(RadixPorts.bits bs))=rename(fun s=>j(i s))(RadixPorts.bits bs).
Proof. induction bs;[reflexivity|cbn[RadixPorts.bits image_ rename sub_term map]in *;f_equal;f_equal;apply IHbs]. Qed.
Lemma view_image {S X Y:Set}(i:RadixPorts.symbol->S)(j:S->lab)(sub:X->term lab Y)f xs:
 image_ j sub(rename i(RadixScatterNextAtlasStream.view_wire f xs))=rename(fun s=>j(i s))(RadixScatterNextAtlasStream.view_wire f xs).
Proof. induction xs as[|[s len] rest IH];[reflexivity|].
 lazymatch goal with |- _ = ?rhs =>change(node(j(i RadixPorts.Branch))[node(j(i RadixPorts.Single))[image_ j sub(rename i(RadixPorts.bits(digits f s)));image_ j sub(rename i(RadixPorts.bits(digits f len)))];image_ j sub(rename i(RadixScatterNextAtlasStream.view_wire f rest))]=rhs)end;
 rewrite !word_image,IH;reflexivity. Qed.
Lemma atlas_image {S X Y:Set}(i:RadixPorts.symbol->S)(j:S->lab)(sub:X->term lab Y)f vs:
 image_ j sub(rename i(RadixScatterNextAtlasStream.atlas_wire f vs))=rename(fun s=>j(i s))(RadixScatterNextAtlasStream.atlas_wire f vs).
Proof. induction vs;[reflexivity|]. lazymatch goal with |- _ = ?rhs =>change(node(j(i RadixPorts.Branch))[image_ j sub(rename i(RadixScatterNextAtlasStream.view_wire f a));image_ j sub(rename i(RadixScatterNextAtlasStream.atlas_wire f vs))]=rhs)end;rewrite view_image,IHvs;reflexivity. Qed.
Lemma zeros_image {X Y:Set}(sub:X->term lab Y)n:image_ (@gg b) sub(RadixSerialGauge.blank b n)=blank n.
Proof. induction n;[reflexivity|change(node(froms(RadixPorts.Digit false))[image_ (@gg b) sub(RadixSerialGauge.blank b n)]=node(froms(RadixPorts.Digit false))[rename froms(RadixPorts.bits(repeat false n))]);now rewrite IHn]. Qed.
Lemma raw_image {X Y:Set}(sub:X->term lab Y)n:image_ (@gg b) sub(RadixSerialGauge.rawblank b n)=native_word(repeat false n).
Proof. induction n;[reflexivity|change(node(tos(RadixPorts.Digit false))[image_ (@gg b) sub(RadixSerialGauge.rawblank b n)]=node(tos(RadixPorts.Digit false))[native_word(repeat false n)]);now rewrite IHn]. Qed.
Lemma orig_image {X Y:Set}(sub:X->term lab Y)bs:image_ (@gg b) sub(RadixSerialGauge.word b bs)=original bs.
Proof. induction bs;[reflexivity|change(node(@Front b(dir(RadixPositionPorts.Bit RadixPositionPorts.Dir a)))[image_ (@gg b) sub(RadixSerialGauge.word b bs)]=node(@Front b(dir(RadixPositionPorts.Bit RadixPositionPorts.Dir a)))[original bs]);now rewrite IHbs]. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Theorem header {A:Set} q f vs bs pin(dirs ix zero ceil words mark a lim saved:term lab A):
 let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let F:=6+2*e in let rw:=w+4*e in
 length bs=3+w -> S pin<2^f -> Forall(Forall(RadixAtlasWidth.fits f))vs ->
 let store:=kept dirs ix zero ceil words mark a lim saved in
 exists d,wire(receive f vs bs pin dirs ix zero ceil words mark a lim saved)d d
 (launched F vs pin(repeat false w)(blank F)(blank rw)(original bs)store) /\
 d<=(6*F+2*f+11)*SparseViewNames.piece_count vs+4*length vs+3*F+f+2*w+15.
Proof. intros e w F rw Size Fit All store.
 set(k1:=c Prepare[from_atlas f vs;value f(S pin);store]);set(k2:=c After[value f(S pin);native_word(repeat false w);blank rw;original bs;store]);
 set(k3:=c Ready[to_atlas F vs;native_word(repeat false w);blank rw;original bs;store]).
 pose proof(@RadixSerialGauge.serial b unit q bs(var tt)Size)as R;fold w e F rw in R.
 pose proof(@transfer _ unit A (@gg b)(fun _=>k1)(@RadixSerialGauge.pos b)(@RadixSerialGauge.table b)(@gp b)(@ghit b)_ _ _ _ R)as D.
 change(wire(equation(image_ (@gg b)(fun _:unit=>k1)(RadixSerialGauge.word b bs))(gw(RadixSerialGauge.Skip b(Fin.FS(Fin.FS Fin.F1)))[k1]))(2*w+7)(2*w+7)
 (equation(gw(RadixSerialGauge.Built b)[image_ (@gg b)(fun _:unit=>k1)(RadixSerialGauge.word b bs);image_ (@gg b)(fun _:unit=>k1)(RadixSerialGauge.rawblank b w);image_ (@gg b)(fun _:unit=>k1)(RadixSerialGauge.blank b F);image_ (@gg b)(fun _:unit=>k1)(RadixSerialGauge.blank b rw)])k1))in D.
 rewrite orig_image,raw_image,!zeros_image in D.
 destruct(@RadixAtlasWidth.atlas_fields unit f F vs All(var tt))as[r[P B]].
 pose proof(@transfer _ unit A (@aw b)(fun _=>k2)RadixAtlasWidth.pos RadixAtlasWidth.table(@ap b)(@whit b)_ _ _ _ P)as T0.
 change(wire(equation(image_ (@aw b)(fun _:unit=>k2)(rename RadixAtlasWidth.K(RadixScatterNextAtlasStream.atlas_wire f vs)))(op RadixAtlasWidth.WalkAtlas[image_ (@aw b)(fun _:unit=>k2)(rename RadixAtlasWidth.K(RadixPorts.bits(repeat false F)));k2]))r r
 (equation(op RadixAtlasWidth.Pair[image_ (@aw b)(fun _:unit=>k2)(rename RadixAtlasWidth.K(RadixPorts.bits(repeat false F)));image_ (@aw b)(fun _:unit=>k2)(rename RadixAtlasWidth.Out(RadixScatterNextAtlasStream.atlas_wire F vs))])k2))in T0.
 rewrite !atlas_image,word_image in T0.
 destruct(@RadixAtlasWidth.field unit f F(S pin)(var tt)Fit)as[t[Q C0]].
 pose proof(@transfer _ unit A (@aw b)(fun _=>k3)RadixAtlasWidth.pos RadixAtlasWidth.table(@ap b)(@whit b)_ _ _ _ Q)as T1.
 change(wire(equation(image_ (@aw b)(fun _:unit=>k3)(rename RadixAtlasWidth.K(RadixPorts.bits(digits f(S pin)))))(op RadixAtlasWidth.Resize[image_ (@aw b)(fun _:unit=>k3)(rename RadixAtlasWidth.K(RadixPorts.bits(repeat false F)));k3]))t t
 (equation(op RadixAtlasWidth.Pair[image_ (@aw b)(fun _:unit=>k3)(rename RadixAtlasWidth.K(RadixPorts.bits(repeat false F)));image_ (@aw b)(fun _:unit=>k3)(rename RadixAtlasWidth.Out(RadixPorts.bits(digits F(S pin))))])k3))in T1.
 rewrite !word_image in T1;eexists;split.
 - step1;eapply RadixBackendWire.link;[exact D|];step1;eapply RadixBackendWire.link;[exact T0|];step1;eapply RadixBackendWire.link;[exact T1|fire].
 - lia. Qed.
End Header.
Print Assumptions header.
