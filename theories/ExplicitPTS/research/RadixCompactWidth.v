From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactWidthHost RadixMapped RadixRAMTreeNames RadixCompactAllocation.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Run.
Variable b:nat.
Local Abbreviation T:=(RadixCompactWidthHost.label b).
Local Abbreviation i:=(@RadixCompactWidthHost.front b).
Local Abbreviation pos:=(@RadixCompactWidthHost.pos b).
Local Abbreviation tab:=(@RadixCompactWidthHost.table b).
Definition left s:=@RadixCompactWidthHost.base b(@RadixParkRestart.backend b s).
Definition right s:=i(RadixRAMTreeWidth.data s).
Local Abbreviation syntax:=(fun x=>left(RadixBackendRelocate.Old x)).
Local Abbreviation from_syntax:=(fun x=>i(RadixRAMTreeWidth.from_syntax x)).
Local Abbreviation sub x :=(fun _:unit=>x).
Lemma head h:left(RadixBackendRelocate.hd h)=right(RadixBackendRelocate.hd h).
Proof. destruct h;try destruct b0;reflexivity. Qed.
Lemma word {A:Set} bs:rename syntax(@RadixBackendSyntax.word A bs)=rename from_syntax(RadixBackendSyntax.word bs).
Proof. induction bs;[reflexivity|];change(@node T A (left(RadixBackendRelocate.hd(Digit a)))[rename syntax(RadixBackendSyntax.word bs)]=node(right(RadixBackendRelocate.hd(Digit a)))[rename from_syntax(RadixBackendSyntax.word bs)]);now rewrite head,IHbs. Qed.
Lemma tag s d:syntax(RadixBackendSyntax.New(RadixBackendSyntax.Syntax s d))=from_syntax(RadixBackendSyntax.New(RadixBackendSyntax.Syntax s d)).
Proof. reflexivity. Qed.
Lemma syntax_tree {A:Set}x:rename syntax(@RadixOperandForest.drawing A x)=rename from_syntax(RadixOperandForest.drawing x).
Proof. induction x;cbn[RadixOperandForest.drawing RadixBackendSyntax.make rename map];rewrite tag,word,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma bank {A:Set} t(o:term T A):sub_term(sub(o))(rename right(@RadixBackendRelocate.source unit t))=rename left(@RadixBackendRelocate.source A t).
Proof. unfold RadixBackendRelocate.source;induction t;cbn[datum sub_term rename map];rewrite <-?head,?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma active x y z:RadixRAMTreeWidth.table x y=Some z->tab(i x)(i y)=Some(place i z).
Proof. intro H;apply RadixCompactWidthHost.keep,RadixCompactWidthHost.installed,H. Qed.
Definition initial {A:Set} a t(o:term T A):=equation(node(@RadixCompactWidthHost.ready b)[rename syntax(RadixOperandForest.drawing a);
 node(left(RadixBackendRelocate.New RadixBackendRelocate.Base))[];rename left(RadixBackendRelocate.source t)])(node(@RadixCompactWidthHost.begin_ b)[o]).
Lemma attached {A:Set} a t(o:term T A):
 graft i(sub(o))(RadixRAMTreeWidth.initial false(@RadixOperandForest.drawing unit a)(rename RadixRAMTreeWidth.prep(RadixRAMTreeNames.marks 0))(rename RadixRAMTreeWidth.prep(RadixRAMTreeNames.input_bank t))(var tt))=initial a t o.
Proof. unfold graft,RadixRAMTreeWidth.initial,initial,RadixRAMTreeNames.input_bank;cbn[place sub_graph rename sub_term map];rewrite !rename_twice,RadixOperandShare.ground,<-syntax_tree;change(sub_term(sub(o))(rename(fun z=>i(RadixRAMTreeWidth.prep(RadixRAMTreeNames.body z)))(RadixBackendRelocate.source t)))with(sub_term(sub(o))(rename right(RadixBackendRelocate.source t)));rewrite bank;reflexivity. Qed.
Definition result {A:Set} k a lib t m rs rr db next(o:term T A):=graft i(sub(o))(place RadixRAMTreeWidth.Old(RadixOrdinaryRawBackend.result k false a lib m rs rr(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank t)(var tt)db next)).
Theorem prepared {A:Set} w ws lib a t(o:term T A):let q:=length ws in let k:=3+w in let f:=2+k in let ts:=RadixOrdinaryNames.trees lib a in
 q<2^w->CompactRecords.parse(records(map number ws))=Some lib->scoped_file lib=true->RadixOperandForest.logical a=library_node lib->
 RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a)->
 exists m rs rr ids db next d,RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 RadixOrdinaryLookup.faithful ts f rs ids /\RadixOrdinaryLookup.exact_names ts ids /\RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)db /\
 length next=f /\number next=length(RadixOrdinaryRecords.bank f ts) /\RadixBackendWire.path pos tab(initial a t o)d d(result k a lib t m rs rr db next o) /\d<=1600*(q+1)*f /\
 (Forall(fun x:list bool=>length x=w)ws->NetWords.regular(Nat.log2_up q)t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 size(RadixOrdinaryRawBackend.result k false a lib m rs rr(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank t)(var tt)db next)<=20000*(q+1)*f).
Proof. intros q k f ts Q Parse Sc Eq Width;assert(N:RadixOrdinaryForest.count a<=q)by(unfold RadixOrdinaryForest.count;rewrite Eq,(@RadixOperandRaw.node_count _ _ Parse);apply RadixBackendRelocate.word_bound).
 pose proof(@RadixRAMTreeNames.launch unit false a w(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank t)(var tt)Width)as Start.
 assert(Gap:w<k)by(unfold k;lia).
 assert(Two:2<=k)by(unfold k;lia).
 assert(Cap:2*RadixOrdinaryForest.count a<=2^k).
 { change(2*RadixOrdinaryForest.count a<=2*(2*(2*2^w)));lia. }
 destruct(@RadixOrdinaryRawBackend.connected unit k w false a lib(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank t)(var tt)Eq Width(RadixArgumentLayout.file_legal lib Sc)Gap Two Cap)as(m&rs&rr&ids&db&next&d&Good&Roots&Fai&Names&Reg&Len&Val&Run&Cost).
 assert(Old:forall p n h,RadixOrdinaryRawHost.table p n=Some h->RadixRAMTreeWidth.table(RadixRAMTreeWidth.Old p)(RadixRAMTreeWidth.Old n)=Some(place RadixRAMTreeWidth.Old h))by(intros p n h E;now rewrite RadixRAMTreeWidth.inherited,E).
 pose proof(@RadixMapped.mapped _ _ unit RadixRAMTreeWidth.Old RadixOrdinaryRawHost.pos RadixRAMTreeWidth.pos RadixOrdinaryRawHost.table RadixRAMTreeWidth.table(fun _=>eq_refl)Old _ _ _ _ Run)as R.
 pose proof(@RadixBackendWire.link _ _ _ _ _ _ _ _ Start _ _ _ R)as C.
 pose proof(@RadixPortUnion.grafted _ _ unit A i(sub(o))RadixRAMTreeWidth.pos pos RadixRAMTreeWidth.table tab(@RadixCompactWidthHost.front_pos b)active _ _ _ _ C)as Physical;rewrite attached in Physical.
 assert(Spend:1+(1+((1+2*w)+1))+d<=1600*(q+1)*f).
 { pose proof(@RadixBackendSyntax.storage_exact unit _ _ (@RadixOperandForest.layout unit a)w Width)as Storage;change(agents(@RadixOperandForest.drawing unit a)=(w+2)*RadixOrdinaryForest.count a)in Storage;rewrite Storage in Cost;unfold f,k in *;nia. }
 exists m,rs,rr,ids,db,next,(1+(1+((1+2*w)+1))+d);repeat first[assumption|split;[assumption|]].
 intros W TreeOK Enc;pose proof(@RadixCompactAllocation.initial_mass w ws a t Width N W TreeOK Enc)as StartSize.
 pose proof(@RadixPositiveSpace.wire_size _ RadixRAMTreeWidth.pos RadixRAMTreeWidth.aux RadixRAMTreeWidth.table 12 RadixRAMTreeWidth.signature unit _ _ _ _ C (@RadixCompactAllocation.initial_shape a t))as EndSize.
 rewrite allocation in EndSize;fold(RadixCompactAllocation.start a t)in EndSize.
 eapply Nat.le_trans;[exact EndSize|].
 exact(@RadixCompactAllocation.output_charge q w _ _ StartSize Spend). Qed.
End Run.
Print Assumptions prepared.
