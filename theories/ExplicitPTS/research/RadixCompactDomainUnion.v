From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactDomain RadixPoolRawHost RadixPoolMerge.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition mem:=RadixCompactDomain.mem.
Definition memory s:=match s with RadixCompactDomain.K p=>RadixPoolRawHost.rh p|_=>None end.
Lemma mem_ref s:memory(mem s)=Some s. Proof. reflexivity. Qed.
Lemma mem_inv q s:memory q=Some s->mem s=q.
Proof. destruct q as[a|c];try discriminate;intros H;unfold mem,RadixCompactDomain.mem;now rewrite(RadixPoolRawHost.raw_inv _ H). Qed.
Lemma mem_rules x y:RadixCompactDomain.table(mem x)(mem y)=option_map(place mem)(RadixRAMTrie.table x y).
Proof. apply RadixCompactDomain.mem_table. Qed.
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
Definition label:=RadixPoolMerge.label B RadixCompactDomain.label.
Definition base:=@RadixPoolMerge.L B RadixCompactDomain.label.
Definition domain:=@RadixPoolMerge.joinr B RadixCompactDomain.label RadixRAMTrie.label embed memory.
Definition native s:=base(embed s).
Definition pos:=RadixPoolMerge.pos positive RadixCompactDomain.pos.
Definition aux:=RadixPoolMerge.aux arity RadixCompactDomain.aux.
Definition table:=RadixPoolMerge.table embed mem project memory rules RadixCompactDomain.table.
Lemma base_table p n:table(base p)(base n)=option_map(place base)(rules p n). Proof. reflexivity. Qed.
Lemma shared s:domain(mem s)=native s. Proof. reflexivity. Qed.
Lemma domain_pos s:pos(domain s)=RadixCompactDomain.pos s.
Proof. apply(@RadixPoolMerge.pol_r B _ _ embed mem memory mem_inv positive RadixCompactDomain.pos);apply polar. Qed.
Lemma domain_aux s:aux(domain s)=RadixCompactDomain.aux s.
Proof. apply(@RadixPoolMerge.aux_r B _ _ embed mem memory mem_inv arity RadixCompactDomain.aux);apply ports. Qed.
Lemma domain_table p n:table(domain p)(domain n)=option_map(place domain)(RadixCompactDomain.table p n).
Proof. apply(@RadixPoolMerge.right_table B _ _ embed mem project memory refl_mem mem_ref mem_inv rules RadixCompactDomain.table RadixRAMTrie.table closed mem_rules). Qed.
Theorem signature k:rules_well_formed positive arity rules k->rules_well_formed pos aux table(Nat.max k 20).
Proof. intro Base;apply(@RadixPoolMerge.bounded B _ _ embed mem project memory invert_mem mem_ref mem_inv positive RadixCompactDomain.pos arity RadixCompactDomain.aux polar ports rules RadixCompactDomain.table);[exact Base|apply RadixCompactDomain.signature]. Qed.
End Host.
Print Assumptions domain_table.
