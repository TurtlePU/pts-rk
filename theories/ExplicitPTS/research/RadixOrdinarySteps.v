From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft CompactRecords CompactScope.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryHost RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLift RadixOrdinaryPorts RadixPoolSteps RadixArgumentFlow RadixArgumentLayout RadixOrdinaryBudget.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition syntax s:=K(RadixPoolSteps.syntax s).
Definition src {U:Set} x:=rename syntax(@drawing U x).
Definition bytes {U:Set} bs:=rename K(@RadixPoolSteps.bytes U bs).
Definition owned {U:Set} w i x:=rename K(@RadixPoolSteps.owned U w i x).
Definition expr {U:Set} w b e:=rename native(@RadixArgumentMachine.drawing U w b e).
Definition pile {U:Set} w b es:=rename ars(@RadixArgumentFlow.stack U w b es).
Definition data {U:Set} w ts:=rename ars(@RadixArgumentFlow.words U w ts RadixJointInput.nil).
Definition dir {U:Set} w ds:=rename ars(@RadixArgumentFlow.directory U w ds).
Definition tape {U:Set} es:=rename ars(@RadixArgumentFlow.events U es).
Definition joint s:=K(RadixPoolHost.K(RadixPositionPorts.Old(RadixDepthHost.Base s))).
Lemma front p n:table(K p)(K n)=option_map(place K)(RadixPoolHost.table p n). Proof. reflexivity. Qed.
Lemma h_active p n g:RadixArgumentHost.table p n=Some g->table(ars p)(ars n)=Some(place ars g).
Proof. intro H;pose proof(@RadixPoolSteps.ahit _ _ _ H)as S;unfold ars;rewrite front,S;cbn[option_map];now rewrite place_twice. Qed.
Lemma arg_active p n g:RadixArgumentMachine.table p n=Some g->table(native p)(native n)=Some(place native g).
Proof. intro E;pose proof(@h_active _ _ _ (@RadixArgumentHost.ahit _ _ _ E))as G;now rewrite place_twice in G. Qed.
Lemma j_active p n g:RadixJointNameHost.table p n=Some g->table(joint p)(joint n)=Some(place joint g).
Proof. intro E;pose proof(@RadixDepthHost.input_hit _ _ _ E)as A;pose proof(@RadixPositionPorts.front_hit _ _ _ A)as B;unfold joint;rewrite front,RadixPoolHost.front,B;cbn[option_map];now rewrite !place_twice. Qed.
Lemma ground {U V:Set} bs(f:U->term label V):sub_term f(@bytes U bs)=bytes bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K (fun X=>@RadixPoolSteps.bytes X bs));intros;apply RadixPoolSteps.ground. Qed.
Lemma own_ground {U V:Set} w i x(f:U->term label V):sub_term f(@owned U w i x)=owned w i x.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPoolSteps.owned X w i x));intros;apply RadixPoolSteps.oterm. Qed.
Lemma aword {U:Set} bs:rename ars(@RadixArgumentFlow.bytes U bs)=bytes bs.
Proof. unfold ars,bytes;rewrite <-RadixPoolSteps.abytes,rename_twice;reflexivity. Qed.
Lemma nword {U:Set} bs:rename native(@RadixArgumentMachine.bytes U bs)=bytes bs.
Proof. unfold native;rewrite <-aword,<-RadixArgumentFlow.abytes,rename_twice;reflexivity. Qed.
Lemma atree {U:Set} w i x:rename native(@RadixArgumentMachine.source U w i x)=owned w i x.
Proof. unfold native,RadixArgumentMachine.source,owned,RadixPoolSteps.owned;now rewrite !rename_twice. Qed.
Lemma eground {U V:Set} w b e(f:U->term label V):sub_term f(@expr U w b e)=expr w b e.
Proof. unfold expr,native;rewrite <-(rename_twice RadixArgumentHost.fromA ars),<-(rename_twice RadixArgumentHost.fromA ars);apply(@RadixOrdinaryLift.ground _ _ _ _ ars (fun X=>rename RadixArgumentHost.fromA(@RadixArgumentMachine.drawing X w b e)));intros;apply RadixArgumentFlow.expr_ground. Qed.
Lemma stack_ground {U V:Set} w b es(f:U->term label V):sub_term f(@pile U w b es)=pile w b es.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ ars(fun X=>@RadixArgumentFlow.stack X w b es));intros;apply RadixArgumentFlow.stack_ground. Qed.
Lemma dir_ground {U V:Set} w es(f:U->term label V):sub_term f(@dir U w es)=dir w es.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ ars(fun X=>@RadixArgumentFlow.directory X w es));intros;apply RadixArgumentFlow.dir_ground. Qed.
Lemma tape_ground {U V:Set} es(f:U->term label V):sub_term f(@tape U es)=tape es.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ ars(fun X=>@RadixArgumentFlow.events X es));intros;apply RadixArgumentFlow.tape_ground. Qed.
Lemma data_ground {U V:Set} w ts(f:U->term label V):sub_term f(@data U w ts)=data w ts.
Proof. induction ts;[reflexivity|]. change(node(ars(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Cons)))[sub_term f(rename ars(RadixArgumentFlow.bytes(digits(S(S w))(PRAMNames.token_word a))));sub_term f(data w ts)]=node(ars(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Cons)))[rename ars(RadixArgumentFlow.bytes(digits(S(S w))(PRAMNames.token_word a)));data w ts]);now rewrite !aword,ground,IHts. Qed.
Lemma source_g {U V:Set} x(f:U->term label V):sub_term f(rename K(@RadixPoolSteps.source U x))=src x.
Proof. unfold src,RadixPoolSteps.source;rewrite rename_twice;apply RadixOperandShare.ground. Qed.
Lemma copy {U:Set} x(k:term label U):RadixBackendWire.path pos table(equation(src x)(cp RadixOperandCopy.Clone[k]))(RadixOperandCopy.fee x)(RadixOperandCopy.fee x)(equation(cp RadixOperandCopy.Pair[src x;src x])k).
Proof. pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>k)RadixPoolHost.pos pos RadixPoolHost.table table(fun _=>eq_refl)front _ _ _ _(@RadixPoolSteps.copy_tree unit x(var tt)))as H;
 unfold graft in H;cbn [place sub_graph RadixPoolHost.orig rename sub_term map]in H;now rewrite !source_g in H. Qed.
Lemma number {U:Set} w x(k:term label U):RadixOrdinaryForest.count x<=2^w->RadixBackendWire.path pos table(equation(src x)(num RadixOperandOwner.Assign[bytes(digits w 0);k]))(RadixOperandOwner.fee w x)(RadixOperandOwner.fee w x)
 (equation(num RadixOperandOwner.Done[owned w 0 x;bytes(digits w(RadixOrdinaryForest.count x))])k).
Proof. intro Bound;pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>k)RadixPoolHost.pos pos RadixPoolHost.table table(fun _=>eq_refl)front _ _ _ _(@RadixPoolSteps.number unit w x(var tt)Bound))as H;
 unfold graft in H;cbn [place sub_graph RadixPoolHost.oz rename sub_term map]in H;
 pose proof(@ground unit U)as G;pose proof(@own_ground unit U)as O;unfold bytes in G;unfold owned in O;now rewrite source_g,!G,O in H. Qed.
Lemma split_zero {U:Set} w(k:term label U):RadixBackendWire.path pos table(equation(bytes(digits w 0))(num(RadixOperandOwner.Tick false)[k]))(2*w+1)(2*w+1)(equation(num RadixOperandOwner.Digits[bytes(digits w 0);bytes(digits w 0)])k).
Proof. assert(Fit:0<2^w)by(assert(2^w<>0)by(apply Nat.pow_nonzero;lia);lia);pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>k)RadixPoolHost.pos pos RadixPoolHost.table table(fun _=>eq_refl)front _ _ _ _(@RadixPoolSteps.tick unit w 0 false(var tt)Fit))as H;
 unfold graft in H;cbn [place sub_graph RadixPoolHost.oz rename sub_term map]in H;pose proof(@ground unit U)as G;unfold bytes in G;now rewrite !G in H. Qed.
Lemma project {U:Set} w b x(k:term label U):T.width_ok b(@drawing U x)->RadixBackendWire.path pos table(equation(owned w 0 x)(proj RadixOrdinaryPorts.Visit[k]))(RadixOrdinaryPorts.cost x)(RadixOrdinaryPorts.cost x)
 (equation(proj RadixOrdinaryPorts.Done[expr w b(RadixOrdinaryForest.project x 0)])k).
Proof. intro Width;pose proof(@RadixOrdinaryLift.active _ _ _ _ installed(fun _:unit=>k)RadixOrdinaryPorts.pos pos RadixOrdinaryPorts.table table pol actual _ _ _ _(@RadixOrdinaryPorts.project_words unit w b x(@RadixArgumentFlow.var_width U unit b x Width)0(var tt)))as H;
 unfold graft,RadixOrdinaryPorts.start,RadixOrdinaryPorts.finish in H;cbn [place sub_graph RadixOrdinaryPorts.c rename sub_term map]in H;
 unfold RadixOrdinaryPorts.source,RadixOrdinaryPorts.drawn in H;rewrite !rename_twice in H;change(fun s=>installed(RadixOrdinaryPorts.K s))with native in H;
 rewrite atree,own_ground in H;pose proof(@eground unit U)as G;unfold expr in G;now rewrite G in H. Qed.
