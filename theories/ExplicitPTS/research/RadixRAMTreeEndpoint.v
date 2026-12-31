From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeHost RadixRAMTreeJobUnion RadixRAMTreeSerial RadixRAMTreeReclaim RadixRAMTrie RadixRAMTreeLoop RadixRAMTreeRuns RadixPortFallback RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive byte:Set:=RawEnd|RamEnd|RamOne.
Definition native b:=match b with RawEnd=>RadixRAMTreeHost.read(RadixRAMTreeSerial.dat NetWords.E)|RamEnd=>RadixRAMTreeHost.queue(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd NetWords.E))|RamOne=>RadixRAMTreeHost.queue(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd(NetWords.Digit true)))end.
Definition eq_at (s:RadixRAMTreeHost.label)b:{s=native b}+{s<>native b}.
Proof. destruct b;RadixPortFallback.decide_tag. Defined.
Definition bytes:=[RawEnd;RamEnd;RamOne].
Definition view:=RadixPortFallback.find_tag bytes native eq_at.
Lemma known s b:view s=Some b->native b=s. Proof. apply RadixPortFallback.exact_tag. Qed.
Lemma reflect b:view(native b)=Some b.
Proof. apply RadixPortFallback.reflect_tag;[intros [];cbn[bytes In];tauto|intros[][];congruence||reflexivity||discriminate]. Qed.
Inductive label:Set:=Old(s:RadixRAMTreeHost.label)|Result|EndTrue|Answer(b:bool).
Definition pos k:=match k with Old s=>RadixRAMTreeHost.pos s|Answer _=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMTreeHost.aux s|Answer _=>0|_=>1 end.
Definition v:=@var label nat.
Definition answer {A:Set} b(o:term label A):=equation(node(Answer b)[])o.
Definition out {A:Set}(o:term label A):=node Result[o].
Definition special b n:=match b,n with RawEnd,Result|RamEnd,Result=>Some(answer false(v 0))|RamOne,Result=>Some(equation(v 0)(node EndTrue[v 1]))|RamEnd,EndTrue=>Some(answer true(v 0))|_,_=>None end.
Definition table c p n:=match p,n with Old s,Old t=>option_map(place Old)(RadixRAMTreeHost.table c s t)|Old s,k=>match view s with Some b=>special b k|None=>None end|_,_=>None end.
Lemma older c p n:table c(Old p)(Old n)=option_map(place Old)(RadixRAMTreeHost.table c p n). Proof. reflexivity. Qed.
Lemma bounds b n g:special b n=Some g->pos(Old(native b))=true /\pos n=false /\Permutation(free_names g)(seq 0(aux(Old(native b))+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=32.
Proof. destruct b,n;try discriminate;intro E;injection E as <-;repeat split;try reflexivity;first[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia]. Qed.
Theorem signature c:rules_well_formed pos aux(table c)(Nat.max(Nat.max 32(Nat.max(12+c)20))32).
Proof. intros[p| | |b][n| | |h]g E;try discriminate.
 { rewrite older in E;destruct(RadixRAMTreeHost.table c p n)as[z|]eqn:R;try discriminate;injection E as <-;exact(@embedded _ _ Old RadixRAMTreeHost.pos pos RadixRAMTreeHost.aux aux(RadixRAMTreeHost.table c)_ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)(RadixRAMTreeHost.signature c)R). }
 all:cbn[table]in E;destruct(view p)as[b|]eqn:B;try discriminate;rewrite <-(known _ B);match type of E with special ?b ?n=Some _=>destruct(@bounds b n g E)as[P[N[F[G[A Size]]]]];repeat split;try assumption;lia end. Qed.
Lemma false_raw c {A:Set}(o:term label A):RadixBackendWire.path pos(table c)(equation(node(Old(native RawEnd))[])(out o))1 1(answer false o).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;unfold out;cbn [encounter table];now rewrite reflect. Qed.
Lemma returned c {A:Set} b(o:term label A):let nil:=node(Old(native RamEnd))[]in let yes:=node(Old(native RamOne))[nil]in
 RadixBackendWire.path pos(table c)(equation(if b:bool then yes else nil)(out o))(if b then 2 else 1)(if b then 2 else 1)(answer b o).
Proof. intros nil yes;destruct b;unfold yes,nil,out;[change 2 with(1+1);eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;cbn [encounter table];try rewrite reflect;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;cbn[encounter table];try rewrite reflect;reflexivity]|apply RadixBackendWire.one,RadixBackendWire.firing;cbn[encounter table];try rewrite reflect;reflexivity]. Qed.
Print Assumptions returned.
Print Assumptions false_raw.
Print Assumptions signature.
