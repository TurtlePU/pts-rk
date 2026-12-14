From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolOverlay RadixRAMTreeWidth.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation W:=RadixRAMTreeWidth.label.
Definition view(s:W):=match s with
 |RadixRAMTreeWidth.Old(RadixOrdinaryRawHost.K(@RadixPoolMerge.L _ _(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K x))))=>Some x|_=>None end.
Lemma reflected x:view(RadixRAMTreeWidth.pool x)=Some x. Proof. reflexivity. Qed.
Lemma known s x:view s=Some x->RadixRAMTreeWidth.pool x=s.
Proof. unfold view;repeat lazymatch goal with |-context[match ?t with _=>_ end]=>destruct t;try discriminate end;intros E;now injection E as <-. Qed.
Section Host.
Variable b:nat.
Local Abbreviation push:=RadixRAMTreeWidth.pool.
Local Abbreviation P:=RadixRAMTreeWidth.pos.
Local Abbreviation A:=RadixRAMTreeWidth.aux.
Local Abbreviation R:=RadixRAMTreeWidth.table.
Definition label:=@RadixPoolOverlay.label W b.
Definition base:=@RadixPoolOverlay.old W b.
Definition supply:=@RadixPoolOverlay.supply W b view P.
Definition front:=RadixPortUnion.install supply.
Definition pos:=@RadixPoolOverlay.pos W b P.
Definition aux:=@RadixPoolOverlay.aux W b A.
Definition inherited:=@RadixPoolOverlay.table W b push view P R.
Lemma common x:RadixPoolHost.pos x=true->front(push x)=base(RadixPoolOverlay.pool b x).
Proof. apply(@RadixPoolOverlay.mapped W b push view P reflected (fun _=>eq_refl)). Qed.
Lemma front_pos s:pos(front s)=P s.
Proof. apply(@RadixPortUnion.installed_pol _ _ supply _ _ (@RadixPoolOverlay.pol W b push view P known(fun _=>eq_refl))). Qed.
Lemma installed p n g:R p n=Some g->inherited(front p)(front n)=Some(place front g).
Proof. apply(@RadixPoolOverlay.active W b push view P A R known(fun _=>eq_refl)12 RadixRAMTreeWidth.signature). Qed.
Lemma bounded:rules_well_formed pos aux inherited(24+S b).
Proof. apply(@RadixPoolOverlay.signature W b push view P A R reflected known(fun _=>eq_refl)(fun _=>eq_refl)12 RadixRAMTreeWidth.signature);lia. Qed.
Definition ready:=base(@RadixParkRestart.backend b(RadixBackendRelocate.New(RadixBackendRelocate.Ready false))).
Definition next:=base(@RadixParkHost.park b(RadixParkPorts.C RadixParkPorts.Continue)).
Definition begin_:=front(RadixRAMTreeWidth.C RadixOperandWidth.Begin).
Definition v:=@var label nat.
Definition start:=equation(node ready[v 0;v 1;v 2])(node begin_[node next(map v(seq 3 7))]).
Definition is_ready(s:label):{s=ready}+{s<>ready}.
Proof. RadixPortFallback.decide_tag. Defined.
Definition is_next(s:label):{s=next}+{s<>next}.
Proof. RadixPortFallback.decide_tag. Defined.
Definition table(p n:label):=if is_next n then if is_ready p then Some start else inherited p n else inherited p n.
Lemma keep p n g:inherited p n=Some g->table p n=Some g.
Proof. unfold table;destruct(is_next n)as[->|N],(is_ready p)as[->|P0];auto;discriminate. Qed.
Lemma safe:conserved(free_names start)(seq 0 10)&&bound_ok start&&graph_arity aux start&&(size start<=?24)=true.
Proof. reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros p n g;unfold table;destruct(is_next n)as[->|N],(is_ready p)as[->|P0];try apply bounded;intros H;injection H as <-;pose proof safe as S0;rewrite !andb_true_iff,Nat.leb_le in S0;destruct S0 as[[[F D] Ar] Size];repeat split;try reflexivity;auto using conservation,internal_ok;eapply Nat.le_trans;[exact Size|lia]. Qed.
Lemma launch {U:Set}(s h bank d e f g j k o:term label U):RadixBackendWire.path pos table
 (equation(node ready[s;h;bank])(node next[d;e;f;g;j;k;o]))1 1
 (equation(node ready[s;h;bank])(node begin_[node next[d;e;f;g;j;k;o]])).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Lemma base_hit p n g:RadixParkRestart.table p n=Some g->table(base p)(base n)=Some(place base g).
Proof. intro H;apply keep;change(option_map(place base)(RadixParkRestart.table p n)=Some(place base g));now rewrite H. Qed.
Lemma master_table p n:let m:=fun x=>base(@RadixParkHost.old b(@RadixFinalPorts.master b x))in
 table(m p)(m n)=option_map(place m)(RadixScatterNextMaster.table p n).
Proof. intro m;change(option_map(place base)(RadixParkHost.table(@RadixParkHost.old b(@RadixFinalPorts.master b p))(@RadixParkHost.old b(@RadixFinalPorts.master b n)))=option_map(place m)(RadixScatterNextMaster.table p n));rewrite RadixParkHost.master_table;destruct(RadixScatterNextMaster.table p n);[cbn[option_map];rewrite place_twice|];reflexivity. Qed.
Lemma native_table p n:let m:=fun x=>base(@RadixParkHost.old b(@RadixFinalPorts.native b x))in
 table(m p)(m n)=option_map(place m)(RadixLevelHost.table p n).
Proof. intro m;change(option_map(place base)(RadixParkHost.table(@RadixParkHost.old b(@RadixFinalPorts.native b p))(@RadixParkHost.old b(@RadixFinalPorts.native b n)))=option_map(place m)(RadixLevelHost.table p n));rewrite RadixParkHost.native_table;destruct(RadixLevelHost.table p n);[cbn[option_map];rewrite place_twice|];reflexivity. Qed.
End Host.
Print Assumptions signature.
