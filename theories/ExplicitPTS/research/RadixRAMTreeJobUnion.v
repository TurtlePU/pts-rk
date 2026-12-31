From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeOverlay RadixRAMTreeUnion RadixRAMTreeReclaim RadixRAMTreeLoop RadixRAMTreeSerial RadixRAMTrie RadixPoolMerge RadixOrdinaryJob RadixOrdinaryJobHost RadixPositiveErase.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive key:Set:=Job(x:RadixOrdinaryJob.label)|Mem(x:RadixRAMTrie.label).
Definition primary k:=match k with Job j=>RadixOrdinaryJobHost.Ord j|Mem m=>RadixOrdinaryJobHost.native_mem m end.
Definition secondary k:=match k with Job j=>RadixRAMTreeUnion.right(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.ord j))|Mem m=>RadixRAMTreeUnion.left(RadixRAMTreeUnion.a m)end.
Definition pview x:=match RadixOrdinaryJobHost.view_ord x with Some j=>Some(Job j)|None=>option_map Mem(RadixOrdinaryJobHost.view_mem x)end.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Local Arguments RadixPositiveErase.Old {_} _.
Definition sview x:=match x with RadixPoolMerge.L l=>option_map Mem(RadixRAMTreeUnion.av l)|RadixPoolMerge.R(RadixRAMTreeReclaim.Old(RadixPositiveErase.Old(RadixRAMTreeLoop.New(RadixRAMTreeLoop.Ord j))))=>Some(Job j)|_=>None end.
Lemma pref k:pview(primary k)=Some k. Proof. destruct k;[unfold pview;cbn [primary];rewrite RadixOrdinaryJobHost.ord_ref|change(option_map Mem(RadixOrdinaryJobHost.view_mem(RadixOrdinaryJobHost.native_mem x))=Some(Mem x));rewrite RadixOrdinaryJobHost.mem_ref];reflexivity. Qed.
Lemma pinv x k:pview x=Some k->primary k=x.
Proof. unfold pview;destruct(RadixOrdinaryJobHost.view_ord x)as[j|]eqn:O;[intro E;injection E as <-;now apply RadixOrdinaryJobHost.ord_inv|destruct(RadixOrdinaryJobHost.view_mem x)as[m|]eqn:X;try discriminate;intro E;injection E as <-;now apply RadixOrdinaryJobHost.mem_inv]. Qed.
Lemma sref k:sview(secondary k)=Some k. Proof. destruct k;[reflexivity|cbn[sview secondary RadixRAMTreeUnion.left];now rewrite RadixRAMTreeUnion.ra]. Qed.
Lemma sinv x k:sview x=Some k->secondary k=x.
Proof. destruct x as[l|r];[cbn[sview];destruct(RadixRAMTreeUnion.av l)as[t|]eqn:X;try discriminate;intro E;injection E as <-;cbn[secondary];now rewrite(@RadixRAMTreeUnion.ia l t X)|unfold sview;intro E;repeat match type of E with context[match ?s with _=>_ end]=>is_var s;destruct s;try discriminate end;injection E as <-;reflexivity]. Qed.
Definition ctab p n:=match p,n with Job x,Job y=>option_map(place Job)(RadixOrdinaryJob.table x y)|Mem x,Mem y=>option_map(place Mem)(RadixRAMTrie.table x y)|_,_=>None end.
Lemma primary_hit p n g:ctab p n=Some g->RadixOrdinaryJobHost.table(primary p)(primary n)=Some(place primary g).
Proof. destruct p as[x|x],n as[y|y];try discriminate;cbn[ctab primary].
 - destruct(RadixOrdinaryJob.table x y)as[z|]eqn:E;try discriminate;intro G;injection G as <-;rewrite place_twice;apply RadixOrdinaryJobHost.job_hit,E.
 - destruct(RadixRAMTrie.table x y)as[z|]eqn:E;try discriminate;intro G;injection G as <-;rewrite RadixOrdinaryJobHost.mem_table,E;cbn[option_map];now rewrite place_twice. Qed.
Lemma mem_secondary m:secondary(Mem m)=RadixRAMTreeUnion.right(RadixRAMTreeUnion.b m). Proof. cbn[secondary];unfold RadixRAMTreeUnion.right,RadixPoolMerge.joinr;now rewrite RadixRAMTreeUnion.rb. Qed.
Lemma ord_secondary j:secondary(Job j)=RadixRAMTreeUnion.right(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.ord j)). Proof. reflexivity. Qed.
Lemma secondary_eq c p n:RadixRAMTreeUnion.table c(secondary p)(secondary n)=option_map(place secondary)(ctab p n).
Proof. destruct p as[x|x],n as[y|y];rewrite ?ord_secondary,?mem_secondary,RadixRAMTreeUnion.right_rules.
 - rewrite RadixRAMTreeReclaim.base_rules;change(RadixRAMTreeLoop.table(RadixRAMTreeLoop.ord x)(RadixRAMTreeLoop.ord y))with(option_map(place RadixRAMTreeLoop.ord)(RadixOrdinaryJob.table x y));cbn[ctab];destruct(RadixOrdinaryJob.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity].
 - unfold RadixRAMTreeUnion.b,RadixRAMTreeReclaim.trie;rewrite RadixRAMTreeReclaim.base_rules;reflexivity.
 - unfold RadixRAMTreeUnion.b,RadixRAMTreeReclaim.trie;rewrite RadixRAMTreeReclaim.base_rules;destruct y;reflexivity.
 - rewrite RadixRAMTreeUnion.btable;cbn[ctab];destruct(RadixRAMTrie.table x y);[cbn[option_map];rewrite !place_twice;f_equal;apply RadixPoolMerge.place_ext;intro m;symmetry;apply mem_secondary|reflexivity]. Qed.
Definition label:=RadixPoolMerge.label RadixOrdinaryJobHost.label RadixRAMTreeUnion.lab. Definition before:=@RadixPoolMerge.L RadixOrdinaryJobHost.label RadixRAMTreeUnion.lab. Definition after:=RadixPoolMerge.joinr primary sview.
Definition pos:=RadixPoolMerge.pos RadixOrdinaryJobHost.pos RadixRAMTreeUnion.pos. Definition aux:=RadixPoolMerge.aux RadixOrdinaryJobHost.aux RadixRAMTreeUnion.aux.
Definition table c:=RadixPoolMerge.table primary secondary pview sview RadixOrdinaryJobHost.table(RadixRAMTreeUnion.table c).
Lemma common_pos k:RadixOrdinaryJobHost.pos(primary k)=RadixRAMTreeUnion.pos(secondary k). Proof. destruct k;reflexivity. Qed.
Lemma common_aux k:RadixOrdinaryJobHost.aux(primary k)=RadixRAMTreeUnion.aux(secondary k). Proof. destruct k;reflexivity. Qed.
Lemma sign x:pos(after x)=RadixRAMTreeUnion.pos x. Proof. apply(@RadixPoolMerge.pol_r _ _ _ primary secondary sview sinv RadixOrdinaryJobHost.pos RadixRAMTreeUnion.pos common_pos). Qed.
Lemma arity x:aux(after x)=RadixRAMTreeUnion.aux x. Proof. apply(@RadixPoolMerge.aux_r _ _ _ primary secondary sview sinv RadixOrdinaryJobHost.aux RadixRAMTreeUnion.aux common_aux). Qed.
Lemma job_rules c x y:table c(before x)(before y)=option_map(place before)(RadixOrdinaryJobHost.table x y). Proof. reflexivity. Qed.
Lemma backend_hit c p n g:RadixRAMTreeUnion.table c p n=Some g->table c(after p)(after n)=Some(place after g).
Proof. apply(@RadixRAMTreeOverlay.secondary_hit _ _ _ primary secondary pview sview pref sref sinv _ _ ctab primary_hit(secondary_eq c)). Qed.
Theorem signature c:rules_well_formed pos aux(table c)(Nat.max 32(Nat.max(12+c)20)).
Proof. apply(@RadixPoolMerge.bounded _ _ _ primary secondary pview sview pinv sref sinv RadixOrdinaryJobHost.pos RadixRAMTreeUnion.pos RadixOrdinaryJobHost.aux RadixRAMTreeUnion.aux common_pos common_aux);[apply RadixOrdinaryJobHost.signature|apply RadixRAMTreeUnion.signature]. Qed.
Print Assumptions backend_hit.
Print Assumptions signature.
