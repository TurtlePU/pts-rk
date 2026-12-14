From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolSerial RadixAtlasPorts RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive label:Set:=Front(k:RadixPoolSerial.host)|Back(k:RadixAtlasPorts.label).
Definition fin s:=RadixPoolSerial.Core(RadixPoolWidth.Old(RadixPoolHost.K s)).
Definition fout x:=match x with RadixPoolSerial.Core(RadixPoolWidth.Old(RadixPoolHost.K s))=>Some s|_=>None end.
Definition bin s:=RadixAtlasPorts.Old(RadixSliceHost.Old s).
Definition bout x:=match x with RadixAtlasPorts.Old(RadixSliceHost.Old s)=>Some s|_=>None end.
Lemma fin_exact s k:fout s=Some k->fin k=s. Proof. destruct s as[[[s|s|s]|s]|s|s| |];try discriminate;intro E;now injection E as <-. Qed.
Lemma bin_exact s k:bout s=Some k->bin k=s. Proof. destruct s as[[s|s|s]|s|s|s];try discriminate;intro E;now injection E as <-. Qed.
Definition inst s:=match bout s with Some x=>Front(fin x)|None=>Back s end.
Definition decode s:=match s with Front x=>option_map bin(fout x)|Back x=>match bout x with None=>Some x|_=>None end end.
Lemma reflect s:decode(inst s)=Some s.
Proof. unfold inst;destruct(bout s)as[k|]eqn:E;[change(Some(bin k)=Some s);now rewrite(bin_exact _ E)|cbn[decode];now rewrite E]. Qed.
Lemma exact_label s x:decode s=Some x->inst x=s.
Proof. destruct s as[s|s];unfold decode.
 - destruct(fout s)as[y|]eqn:E;try discriminate;intro H;injection H as <-;change(Front(fin y)=Front s);now rewrite(fin_exact _ E).
 - destruct(bout s)eqn:E;try discriminate;intro H;injection H as <-;unfold inst;now rewrite E. Qed.
Definition pos k:=match k with Front s=>RadixPoolSerial.positive s|Back s=>RadixAtlasPorts.pos s end.
Definition aux k:=match k with Front s=>RadixPoolSerial.arity s|Back s=>RadixAtlasPorts.aux s end.
Lemma polarity x:pos(inst x)=RadixAtlasPorts.pos x. Proof. destruct x as[[x|x|x]|x|x|x];reflexivity. Qed.
Lemma arity x:aux(inst x)=RadixAtlasPorts.aux x. Proof. destruct x as[[x|x|x]|x|x|x];reflexivity. Qed.
Definition supplement p n:option(graph label nat):=match decode p,decode n with
 |Some x,Some y=>option_map(place inst)(RadixAtlasPorts.table x y)|_,_=>None end.
Definition table c p n:=match p,n with Front x,Front y=>match RadixPoolSerial.rules c x y with Some h=>Some(place Front h)|None=>supplement p n end
 |_,_=>supplement p n end.
Lemma fronthit c p n h:RadixPoolSerial.rules c p n=Some h->table c(Front p)(Front n)=Some(place Front h).
Proof. intro H;unfold table;now rewrite H. Qed.
Lemma common c p n:RadixPoolSerial.rules c(fin p)(fin n)=option_map(place fin)(RadixPositionPorts.table p n).
Proof. unfold RadixPoolSerial.rules,fin;rewrite RadixPoolWidth.inherited,RadixPoolHost.front;destruct(RadixPositionPorts.table p n);cbn[option_map];now rewrite ?place_twice. Qed.
Lemma following p n h:RadixPositionPorts.table p n=Some h->RadixAtlasPorts.table(bin p)(bin n)=Some(place bin h).
Proof. intro E;pose proof(RadixSliceHost.front_hit _ _ E)as F;pose proof(RadixAtlasPorts.front_hit _ _ F)as G;rewrite place_twice in G;exact G. Qed.
Lemma supplement_hit p n h:RadixAtlasPorts.table p n=Some h->supplement(inst p)(inst n)=Some(place inst h).
Proof. intro E;unfold supplement;now rewrite !reflect,E. Qed.
Lemma backhit c p n h:RadixAtlasPorts.table p n=Some h->table c(inst p)(inst n)=Some(place inst h).
Proof. intro E;pose proof(supplement_hit _ _ E)as S0;unfold inst at 1 2 in S0;unfold inst at 1 2.
 destruct(bout p)as[x|]eqn:P;destruct(bout n)as[y|]eqn:N;try exact S0.
 unfold table;rewrite common;destruct(RadixPositionPorts.table x y)as[z|]eqn:Base;[|exact S0].
 rewrite <-(bin_exact _ P),<-(bin_exact _ N),(following _ _ Base)in E;injection E as <-;cbn[option_map];now rewrite !place_twice. Qed.
Definition valid cap p n h:=pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=cap.
Lemma supplement_valid p n h:supplement p n=Some h->valid 12 p n h.
Proof. unfold supplement;destruct(decode p)as[x|]eqn:P;try discriminate;destruct(decode n)as[y|]eqn:N;try discriminate;
 destruct(RadixAtlasPorts.table x y)as[z|]eqn:F;try discriminate;intro E;injection E as <-;rewrite <-(exact_label _ P),<-(exact_label _ N);
 exact(@embedded _ _ inst RadixAtlasPorts.pos pos RadixAtlasPorts.aux aux RadixAtlasPorts.table 12 x y z polarity arity RadixAtlasPorts.signature F). Qed.
Theorem signature c:rules_well_formed pos aux(table c)(12+c).
Proof. intros p n h E;destruct p as[p|p],n as[n|n];unfold table in E.
 1: destruct(RadixPoolSerial.rules c p n)as[z|]eqn:F;[injection E as <-;exact(@embedded _ _ Front RadixPoolSerial.positive pos RadixPoolSerial.arity aux(RadixPoolSerial.rules c)(12+c)p n z(fun _=>eq_refl)(fun _=>eq_refl)(RadixPoolSerial.signature c)F)|].
 all:destruct(supplement_valid _ _ E)as[L[R[T[B[A M]]]]];repeat split;try assumption;lia. Qed.
Lemma backend {A B:Set} c (sub:A->term label B)g d v h:RadixBackendWire.path RadixAtlasPorts.pos RadixAtlasPorts.table g d v h->
 RadixBackendWire.path pos(table c)(graft inst sub g)d v(graft inst sub h).
Proof. intro Run;induction Run;[constructor|];eapply RadixBackendWire.step;[|exact IHRun];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ inst RadixAtlasPorts.pos pos RadixAtlasPorts.table(table c)polarity (@backhit c) A B sub _ _ _ H). Qed.
