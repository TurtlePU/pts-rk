From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixPoolPad RadixPoolEmit RadixPoolPadFlow RadixPoolRawHost RadixPoolMerge RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition mem s:=RadixPoolPad.K(RadixPoolEmit.K(RadixPoolRawHost.pl s)).
Definition memory s:=match s with RadixPoolPad.K(RadixPoolEmit.K p)=>RadixPoolRawHost.ph p|_=>None end.
Lemma mem_ref s:memory(mem s)=Some s. Proof. reflexivity. Qed.
Lemma mem_inv q s:memory q=Some s->mem s=q.
Proof. destruct q as[[a|a|a]|c];try discriminate;intros H;unfold mem;rewrite(RadixPoolRawHost.pl_inv _ H);reflexivity. Qed.
Lemma mem_rules x y:RadixPoolPad.table(mem x)(mem y)=option_map(place mem)(RadixRAMTrie.table x y).
Proof. unfold mem;rewrite RadixPoolPad.native,RadixPoolEmit.native,RadixPoolRawHost.pl_rules;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Definition item s:=RadixPoolPad.K(RadixPoolEmit.I s).
Definition as_item s:=match s with RadixPoolPad.K(RadixPoolEmit.I k)=>Some k|_=>None end.
Lemma item_ref k:as_item(item k)=Some k. Proof. reflexivity. Qed.
Lemma item_inv q s:as_item q=Some s->item s=q.
Proof. destruct q as[[a|a|a]|c];try discriminate;intros H;now injection H as <-. Qed.
Section Host.
Variable B:Set.
Variable embed:RadixRAMTrie.label->B.
Variable project:B->option RadixRAMTrie.label.
Hypothesis refl_mem:forall s,project(embed s)=Some s.
Hypothesis invert_mem:forall b s,project b=Some s->embed s=b.
Variables (positive:B->bool)(arity:B->nat)(rules:B->B->option(graph@{Set Set Set Set} B nat)).
Hypothesis polar:forall s,positive(embed s)=RadixRAMTrie.pos s.
Hypothesis ports:forall s,arity(embed s)=RadixRAMTrie.aux s.
Hypothesis closed:forall p n,rules(embed p)(embed n)=option_map(place embed)(RadixRAMTrie.table p n).
Definition label:=RadixPoolMerge.label B RadixPoolPad.label.
Definition base:=@RadixPoolMerge.L B RadixPoolPad.label.
Definition pad:=@RadixPoolMerge.joinr B RadixPoolPad.label RadixRAMTrie.label embed memory.
Definition native s:=base(embed s).
Definition row c:=pad(item c).
Definition pos:=RadixPoolMerge.pos positive RadixPoolPad.pos.
Definition aux:=RadixPoolMerge.aux arity RadixPoolPad.aux.
Definition table:=RadixPoolMerge.table embed mem project memory rules RadixPoolPad.table.
Lemma base_table p n:table(base p)(base n)=option_map(place base)(rules p n). Proof. reflexivity. Qed.
Lemma shared s:pad(mem s)=native s. Proof. reflexivity. Qed.
Lemma pad_pos s:pos(pad s)=RadixPoolPad.pos s.
Proof. apply(@RadixPoolMerge.pol_r B _ _ embed mem memory mem_inv positive RadixPoolPad.pos);apply polar. Qed.
Lemma pad_aux s:aux(pad s)=RadixPoolPad.aux s.
Proof. apply(@RadixPoolMerge.aux_r B _ _ embed mem memory mem_inv arity RadixPoolPad.aux);apply ports. Qed.
Lemma pad_table p n:table(pad p)(pad n)=option_map(place pad)(RadixPoolPad.table p n).
Proof. apply(@RadixPoolMerge.right_table B _ _ embed mem project memory refl_mem mem_ref mem_inv rules RadixPoolPad.table RadixRAMTrie.table closed mem_rules). Qed.
Theorem signature k:rules_well_formed positive arity rules k->rules_well_formed pos aux table(Nat.max k 12).
Proof. intro Base;apply(@RadixPoolMerge.bounded B _ _ embed mem project memory invert_mem mem_ref mem_inv positive RadixPoolPad.pos arity RadixPoolPad.aux polar ports rules RadixPoolPad.table);[exact Base|apply RadixPoolPad.signature]. Qed.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition view_item (s:label):=match s with RadixPoolMerge.L _=>None|RadixPoolMerge.R p=>as_item p end.
Lemma row_ref k:view_item(row k)=Some k. Proof. reflexivity. Qed.
Lemma row_inv q k:view_item q=Some k->row k=q.
Proof. destruct q as[b|r];try discriminate;intro E;destruct(item_inv _ E);reflexivity. Qed.
End Host.
Print Assumptions pad_table.
