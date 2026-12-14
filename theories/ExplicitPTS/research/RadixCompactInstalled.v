From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactDomainUnion RadixCompactPadUnion RadixCompactDomain RadixPoolPad RadixPoolMerge.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Install.
Variable A:Set.
Variables (mem:RadixRAMTrie.label->A)(project:A->option RadixRAMTrie.label).
Variables (p:A->bool)(a:A->nat)(table_:A->A->option(graph@{Set Set Set Set} A nat)).
Hypotheses (reflected:forall m,project(mem m)=Some m)(inverse:forall t m,project t=Some m->mem m=t)
 (polar:forall m,p(mem m)=RadixRAMTrie.pos m)(ports:forall m,a(mem m)=RadixRAMTrie.aux m)
 (rules:forall x y,table_(mem x)(mem y)=option_map(place mem)(RadixRAMTrie.table x y)).
Definition layer:=RadixCompactDomainUnion.label A.
Local Notation base1:=(@RadixCompactDomainUnion.base A).
Local Notation nat1:=(RadixCompactDomainUnion.native mem).
Definition view1 (x:layer):=match x with @RadixPoolMerge.L _ _ s=>project s|_=>None end.
Lemma native_ref m:view1(nat1 m)=Some m. Proof. apply reflected. Qed.
Lemma native_inv s m:view1 s=Some m->nat1 m=s. Proof. destruct s as[s|c];[cbn[view1];intro H;unfold nat1,RadixCompactDomainUnion.base;now rewrite(inverse H)|discriminate]. Qed.
Definition table1:=RadixCompactDomainUnion.table mem project table_.
Lemma native_rules x y:table1(nat1 x)(nat1 y)=option_map(place nat1)(RadixRAMTrie.table x y).
Proof. change(option_map(place base1)(table_(mem x)(mem y))=option_map(place nat1)(RadixRAMTrie.table x y));rewrite rules;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Definition label:=RadixCompactPadUnion.label layer.
Local Notation base2:=(@RadixCompactPadUnion.base layer).
Definition backend x:=base2(base1 x).
Definition domain x:=base2(RadixCompactDomainUnion.domain mem x).
Definition pad:=RadixCompactPadUnion.pad nat1.
Definition native x:=backend(mem x).
Definition pos:=RadixCompactPadUnion.pos(RadixCompactDomainUnion.pos p).
Definition aux:=RadixCompactPadUnion.aux(RadixCompactDomainUnion.aux a).
Definition table:=RadixCompactPadUnion.table nat1 view1 table1.
Lemma backend_table x y:table(backend x)(backend y)=option_map(place backend)(table_ x y).
Proof. unfold table,backend,table1;rewrite RadixCompactPadUnion.base_table,RadixCompactDomainUnion.base_table;destruct(table_ x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma domain_table x y:table(domain x)(domain y)=option_map(place domain)(RadixCompactDomain.table x y).
Proof. unfold table,domain,table1;rewrite RadixCompactPadUnion.base_table,(@RadixCompactDomainUnion.domain_table A mem project reflected table_ rules);destruct(RadixCompactDomain.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma pad_table x y:table(pad x)(pad y)=option_map(place pad)(RadixPoolPad.table x y).
Proof. apply(@RadixCompactPadUnion.pad_table layer nat1 view1 native_ref table1 native_rules). Qed.
Lemma domain_pos x:pos(domain x)=RadixCompactDomain.pos x. Proof. apply(@RadixCompactDomainUnion.domain_pos A mem p polar). Qed.
Lemma domain_aux x:aux(domain x)=RadixCompactDomain.aux x. Proof. apply(@RadixCompactDomainUnion.domain_aux A mem a ports). Qed.
Lemma pad_pos x:pos(pad x)=RadixPoolPad.pos x. Proof. apply(@RadixCompactPadUnion.pad_pos layer nat1(RadixCompactDomainUnion.pos p)polar). Qed.
Lemma pad_aux x:aux(pad x)=RadixPoolPad.aux x. Proof. apply(@RadixCompactPadUnion.pad_aux layer nat1(RadixCompactDomainUnion.aux a)ports). Qed.
Lemma words x:domain(RadixCompactDomainUnion.mem x)=pad(RadixCompactPadUnion.mem x). Proof. reflexivity. Qed.
Theorem signature k:rules_well_formed p a table_ k->rules_well_formed pos aux table(Nat.max(Nat.max k 20)12).
Proof. intro Base;eapply(@RadixCompactPadUnion.signature layer nat1 view1 native_inv _ _ table1 polar ports);eapply(@RadixCompactDomainUnion.signature A mem project inverse _ _ table_ polar ports);exact Base. Qed.
End Install.
Print Assumptions signature.
