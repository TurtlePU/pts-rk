From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryFinalHost RadixOrdinaryRawPorts RadixPoolMerge RadixSliceHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive data:Set:=WordNil|WordCons|WordEnd|WordBit(b:bool)|RangeNil|RangeCons|RangeEnd|RangeBit(b:bool).
Definition inherited_data a:=match a with WordNil=>RadixSliceHost.WordNil|WordCons=>RadixSliceHost.WordCons|WordEnd=>RadixSliceHost.TokenEnd|WordBit b=>RadixSliceHost.TokenBit b|RangeNil=>RadixSliceHost.EmptyList|RangeCons=>RadixSliceHost.SpanCell|RangeEnd=>RadixSliceHost.AbsoluteEnd|RangeBit b=>RadixSliceHost.AbsoluteBit b end.
Definition decode_data a:=match a with RadixSliceHost.WordNil=>Some WordNil|RadixSliceHost.WordCons=>Some WordCons|RadixSliceHost.TokenEnd=>Some WordEnd|RadixSliceHost.TokenBit b=>Some(WordBit b)|RadixSliceHost.EmptyList=>Some RangeNil|RadixSliceHost.SpanCell=>Some RangeCons|RadixSliceHost.AbsoluteEnd=>Some RangeEnd|RadixSliceHost.AbsoluteBit b=>Some(RangeBit b)|_=>None end.
Definition ctl_data a:=match a with WordNil=>RadixOrdinaryRawPorts.Nil|WordCons=>RadixOrdinaryRawPorts.Cons|WordEnd=>RadixOrdinaryRawPorts.WordEnd|WordBit b=>RadixOrdinaryRawPorts.WordBit b|RangeNil=>RadixOrdinaryRawPorts.RangesEnd|RangeCons=>RadixOrdinaryRawPorts.Range|RangeEnd=>RadixOrdinaryRawPorts.SpanEnd|RangeBit b=>RadixOrdinaryRawPorts.SpanBit b end.
Definition recover c:=match c with RadixOrdinaryRawPorts.Nil=>Some WordNil|RadixOrdinaryRawPorts.Cons=>Some WordCons|RadixOrdinaryRawPorts.WordEnd=>Some WordEnd|RadixOrdinaryRawPorts.WordBit b=>Some(WordBit b)|RadixOrdinaryRawPorts.RangesEnd=>Some RangeNil|RadixOrdinaryRawPorts.Range=>Some RangeCons|RadixOrdinaryRawPorts.SpanEnd=>Some RangeEnd|RadixOrdinaryRawPorts.SpanBit b=>Some(RangeBit b)|_=>None end.
Inductive common:Set:=D(d:data)|M(m:RadixRAMTrie.label).
Definition to_left a:=RadixOrdinaryFinalHost.base(match a with D d=>RadixPositionPorts.Old(RadixSliceHost.old_head(inherited_data d))|M m=>RadixPositionPorts.Mem m end).
Definition to_right a:=match a with D d=>RadixOrdinaryRawPorts.C(ctl_data d)|M m=>RadixOrdinaryRawPorts.Machine(RadixRAMBuild.Old m)end.
Definition view_left s:=match s with RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolHost.K(RadixPositionPorts.Old y)))=>match RadixSliceHost.old_view y with Some a=>option_map D(decode_data a)|_=>None end
 |RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolHost.K(RadixPositionPorts.Mem m)))=>Some(M m)|_=>None end.
Definition view_right s:=match s with RadixOrdinaryRawPorts.C c=>option_map D(recover c)|RadixOrdinaryRawPorts.Machine(RadixRAMBuild.Old m)=>Some(M m)|_=>None end.
Lemma lref a:view_left(to_left a)=Some a. Proof. destruct a as[d|m];[destruct d|];reflexivity. Qed.
Lemma linv s a:view_left s=Some a->to_left a=s.
Proof. unfold view_left;destruct s as[[[ [y|m|z]|p|p]|p|p]|p|];try discriminate;[destruct(RadixSliceHost.old_view y)as[z|]eqn:E;try discriminate;pose proof(RadixSliceHost.old_exact _ E)as Known;destruct z;try discriminate|];intros H;injection H as <-;try rewrite <-Known;reflexivity. Qed.
Lemma rref a:view_right(to_right a)=Some a. Proof. destruct a as[d|m];[destruct d|];reflexivity. Qed.
Lemma rinv s a:view_right s=Some a->to_right a=s.
Proof. destruct s as[[s|c]|c];try destruct c;try discriminate;intros H;injection H as <-;reflexivity. Qed.
Lemma sign a:RadixOrdinaryFinalHost.pos(to_left a)=RadixOrdinaryRawPorts.pos(to_right a).
Proof. destruct a as[d|m];[destruct d|];reflexivity. Qed.
Lemma degree a:RadixOrdinaryFinalHost.aux(to_left a)=RadixOrdinaryRawPorts.aux(to_right a).
Proof. destruct a as[d|m];[destruct d|];reflexivity. Qed.
Definition common_table p n:=match p,n with M x,M y=>option_map(place M)(RadixRAMTrie.table x y)|_,_=>None end.
Lemma rrules p n:RadixOrdinaryRawPorts.table(to_right p)(to_right n)=option_map(place to_right)(common_table p n).
Proof. destruct p as[x|x],n as[y|y];[destruct x,y;reflexivity|destruct x;reflexivity|destruct y;reflexivity|].
 cbn [to_right common_table];rewrite RadixOrdinaryRawPorts.native,RadixRAMBuild.inherited;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma data_positive d:RadixOrdinaryFinalHost.pos(to_left(D d))=true. Proof. destruct d;reflexivity. Qed.
Lemma no_right_data x d:RadixOrdinaryFinalHost.table x(to_left(D d))=None.
Proof. destruct(RadixOrdinaryFinalHost.table x(to_left(D d)))as[g|]eqn:E;[destruct(RadixOrdinaryFinalHost.signature _ _ E)as[_[N _]];rewrite data_positive in N;discriminate|reflexivity]. Qed.
Lemma lrules p n:RadixOrdinaryFinalHost.table(to_left p)(to_left n)=option_map(place to_left)(common_table p n).
Proof. destruct p as[x|x],n as[y|y].
 - apply no_right_data.
 - destruct x;try destruct b;reflexivity.
 - apply no_right_data.
 - change(match option_map(place RadixOrdinaryHost.K)(option_map(place RadixPoolHost.K)(option_map(place RadixPositionPorts.Mem)(RadixRAMTrie.table x y)))with Some g=>Some(place RadixOrdinaryFinalHost.Prep g)|None=>RadixOrdinaryFinalHost.extra(to_left(M x))(to_left(M y))end=option_map(place to_left)(option_map(place M)(RadixRAMTrie.table x y))).
   destruct(RadixRAMTrie.table x y)as[g|]eqn:E;[cbn[option_map];now rewrite !place_twice|];unfold RadixOrdinaryFinalHost.extra,to_left,RadixOrdinaryFinalHost.base;cbn [RadixOrdinaryFinalHost.view];unfold RadixOrdinaryOverwrite.base,RadixOrdinaryOverwrite.table;rewrite RadixOrdinaryCompare.parent;change(RadixPositionPorts.table(RadixPositionPorts.Mem x)(RadixPositionPorts.Mem y))with(option_map(place RadixPositionPorts.Mem)(RadixRAMTrie.table x y));rewrite E;destruct x as[x|x];try destruct x;reflexivity. Qed.
Definition sum:=RadixPoolMerge.label RadixOrdinaryFinalHost.label RadixOrdinaryRawPorts.label.
Definition l:=@RadixPoolMerge.L RadixOrdinaryFinalHost.label RadixOrdinaryRawPorts.label.
Definition r:=RadixPoolMerge.joinr to_left view_right.
Definition sum_pos:=RadixPoolMerge.pos RadixOrdinaryFinalHost.pos RadixOrdinaryRawPorts.pos.
Definition sum_aux:=RadixPoolMerge.aux RadixOrdinaryFinalHost.aux RadixOrdinaryRawPorts.aux.
Definition sum_table:=RadixPoolMerge.table to_left to_right view_left view_right RadixOrdinaryFinalHost.table RadixOrdinaryRawPorts.table.
Lemma rtable p n:sum_table(r p)(r n)=option_map(place r)(RadixOrdinaryRawPorts.table p n).
Proof. apply(@RadixPoolMerge.right_table _ _ _ to_left to_right view_left view_right lref rref rinv _ _ common_table lrules rrules). Qed.
Lemma rsign s:sum_pos(r s)=RadixOrdinaryRawPorts.pos s. Proof. apply(@RadixPoolMerge.pol_r _ _ _ to_left to_right view_right rinv _ _ sign). Qed.
Lemma raux s:sum_aux(r s)=RadixOrdinaryRawPorts.aux s. Proof. apply(@RadixPoolMerge.aux_r _ _ _ to_left to_right view_right rinv _ _ degree). Qed.
Lemma sum_integrity:rules_well_formed sum_pos sum_aux sum_table 12.
Proof. apply(@RadixPoolMerge.bounded _ _ _ to_left to_right view_left view_right linv rref rinv _ _ _ _ sign degree _ _ 12 12 RadixOrdinaryFinalHost.signature RadixOrdinaryRawPorts.signature). Qed.
Inductive label:Set:=K(s:sum)|Keep|Unpack|Restore|Archive|Context.
Definition before s:=K(l s).
Definition after s:=K(r s).
Definition base s:=before(RadixOrdinaryFinalHost.base s).
Definition pos k:=match k with K s=>sum_pos s|Unpack|Restore|Archive=>true|_=>false end.
Definition aux k:=match k with K s=>sum_aux s|Keep=>11|Unpack=>4|Restore=>5|Archive=>9|Context=>6 end.
Definition v:=@var label nat.
Definition handoff:=equation(v 6)(node(after(RadixOrdinaryRawPorts.C RadixOrdinaryRawPorts.Zip))[v 4;node(after(RadixOrdinaryRawPorts.C RadixOrdinaryRawPorts.Build))[v 9;node Keep[v 0;v 2;v 1;v 3;v 5;v 7;v 8;v 10;v 11;v 12;v 13]]]).
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition ext (p n:sum):=match p,n with RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolHost.K(RadixPositionPorts.C RadixPositionPorts.DirBuilt)))),RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolHost.K(RadixPositionPorts.C RadixPositionPorts.Saved))))=>Some handoff|_,_=>None end.
Definition parked (p:sum):=match p with
 |RadixPoolMerge.R(RadixOrdinaryRawPorts.Machine(RadixRAMBuild.New RadixRAMBuild.Built))=>true|_=>false end.
Definition resume (p:sum):=match p with RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.C RadixOrdinaryHost.Saved))=>Some None
 |RadixPoolMerge.L(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.C(RadixOrdinaryHost.Hold mode)))=>Some(Some mode)|_=>None end.
Definition moved:=equation(node Unpack[v 0;v 2;v 3;node Archive[v 1;v 4;v 5;v 6;v 7;v 8;v 9;v 10;v 11]])(v 12).
Definition recall:=equation(node Restore[v 0;v 1;v 2;v 3;v 4])(v 5).
Definition restored mode:=equation(node(before(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.ars(RadixPoolHost.ready mode))))[v 5;v 6;v 7])(node Context[v 0;v 1;v 2;v 3;v 4;v 8]).
Definition table p n:=match p,n with K x,K y=>match sum_table x y with Some g=>Some(place K g)|None=>ext x y end
 |K x,Keep=>if parked x then Some moved else None|Unpack,K x=>match resume x with Some None=>Some recall|_=>None end
 |Restore,K x=>match resume x with Some(Some m)=>Some(restored m)|_=>None end|_,_=>None end.
Lemma sum_hit p n g:sum_table p n=Some g->table(K p)(K n)=Some(place K g). Proof. change(sum_table p n=Some g->match sum_table p n with Some x=>Some(place K x)|_=>ext p n end=Some(place K g));now intros ->. Qed.
Lemma before_hit p n g:RadixOrdinaryFinalHost.table p n=Some g->table(before p)(before n)=Some(place before g).
Proof. intro E;assert(F:sum_table(l p)(l n)=Some(place l g))by(change(option_map(place l)(RadixOrdinaryFinalHost.table p n)=Some(place l g));now rewrite E);pose proof(@sum_hit _ _ _ F)as Run;now rewrite place_twice in Run. Qed.
Lemma after_hit p n g:RadixOrdinaryRawPorts.table p n=Some g->table(after p)(after n)=Some(place after g).
Proof. intro E;assert(F:sum_table(r p)(r n)=Some(place r g))by(rewrite rtable,E;reflexivity);pose proof(@sum_hit _ _ _ F)as Run;now rewrite place_twice in Run. Qed.
Ltac legal:=injection 1 as <-;split;[reflexivity|];split;[reflexivity|];split;[apply conservation;reflexivity|];split;[apply internal_ok;reflexivity|];split;[reflexivity|cbn;lia].
Lemma ext_ok p n g:ext p n=Some g->pos(K p)=true /\pos(K n)=false /\Permutation.Permutation(free_names g)(seq 0(aux(K p)+aux(K n))) /\bound_linear g /\graph_arity aux g=true /\size g<=12.
Proof. unfold ext;repeat match goal with |-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;legal. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g;destruct p as[p| | | | |],n as[n| | | | |];try discriminate.
 - intros E;change(match sum_table p n with Some x=>Some(place K x)|None=>ext p n end=Some g)in E;destruct(sum_table p n)as[z|]eqn:T;
   [injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)sum_integrity T)|exact(ext_ok _ _ E)].
 - unfold table,parked;repeat match goal with |-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;legal.
 - unfold table,resume;repeat match goal with |-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;legal.
 - unfold table,resume;repeat match goal with |-context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;legal. Qed.
Print Assumptions signature.
