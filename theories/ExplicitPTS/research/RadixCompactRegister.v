From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactSockets RadixCompactInstalled RadixCompactListHost RadixCompactListRules RadixCompactDomainUnion RadixCompactPadUnion RadixPoolMerge.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Variables (A:Set)(mem:RadixRAMTrie.label->A)(project:A->option RadixRAMTrie.label)
 (put:RadixRAMTreeLoop.label->A)(get:A->option RadixRAMTreeLoop.label)(p:A->bool)(a:A->nat)(table_:A->A->option(graph@{Set Set Set Set} A nat)).
Hypotheses (reflected:forall m,project(mem m)=Some m)(inverse:forall t m,project t=Some m->mem m=t)
 (polar:forall m,p(mem m)=RadixRAMTrie.pos m)(ports:forall m,a(mem m)=RadixRAMTrie.aux m)
 (rules:forall x y,table_(mem x)(mem y)=option_map(place mem)(RadixRAMTrie.table x y))
 (tref:forall t,get(put t)=Some t)(tinv:forall a t,get a=Some t->put t=a)
 (tpol:forall x,p(put x)=RadixRAMTreeLoop.pos x)(taux:forall x,a(put x)=RadixRAMTreeLoop.aux x).
Local Notation base:=(@RadixCompactInstalled.backend A).
Local Notation dom:=(RadixCompactInstalled.domain mem).
Local Notation pad:=(RadixCompactInstalled.pad mem).
Definition sockets e:=match e with RadixCompactSockets.Tree t=>base(put t)|RadixCompactSockets.Domain t=>dom t|RadixCompactSockets.Pad t=>pad t end.
Definition inject s:=sockets(RadixCompactSockets.route s).
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Definition scan(s:RadixCompactInstalled.label A):option RadixCompactListRules.socket:=match s with
 |RadixPoolMerge.L(RadixPoolMerge.L z)=>match get z with Some t=>RadixCompactSockets.treetag t|_=>None end
 |RadixPoolMerge.L(RadixPoolMerge.R z)=>RadixCompactSockets.domtag z
 |RadixPoolMerge.R z=>RadixCompactSockets.padtag z end.
Lemma reflect s:RadixCompactListHost.observed s=true->scan(inject s)=Some s.
Proof. intro Use;destruct s;try discriminate;unfold inject;cbn [RadixCompactSockets.route sockets RadixCompactInstalled.backend RadixCompactDomainUnion.base RadixCompactPadUnion.base scan];
 try rewrite tref;try reflexivity;destruct k;reflexivity. Qed.
Lemma invert s k:scan s=Some k->inject k=s.
Proof. destruct s as[[b|d]|q];cbn[scan].
 - destruct(get b)as[t|]eqn:E;try discriminate;intro At;unfold inject;rewrite(@RadixCompactSockets.inversion(RadixCompactSockets.Tree t)k At);cbn[sockets];now rewrite(tinv E).
 - unfold RadixCompactSockets.domtag;intro E;repeat match type of E with context[match ?u with _=>_ end]=>is_var u;destruct u;try discriminate end;injection E as <-;reflexivity.
 - unfold RadixCompactSockets.padtag;intro E;repeat match type of E with context[match ?u with _=>_ end]=>is_var u;destruct u;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma sign x:RadixCompactInstalled.pos p(inject x)=RadixCompactListRules.sign x.
Proof. rewrite <-(RadixCompactSockets.polarity_exact x);unfold inject;destruct(RadixCompactSockets.route x);cbn[RadixCompactSockets.polarity sockets];[apply tpol|apply(@RadixCompactInstalled.domain_pos A mem p polar)|apply(@RadixCompactInstalled.pad_pos A mem p polar)]. Qed.
Lemma degree x:RadixCompactInstalled.aux a(inject x)=RadixCompactListRules.degree x.
Proof. rewrite <-(RadixCompactSockets.arity_exact x);unfold inject;destruct(RadixCompactSockets.route x);cbn[RadixCompactSockets.arity sockets];[apply taux|apply(@RadixCompactInstalled.domain_aux A mem a ports)|apply(@RadixCompactInstalled.pad_aux A mem a ports)]. Qed.
Definition label:=RadixCompactListHost.label(RadixCompactInstalled.label A).
Definition stage:=RadixCompactListHost.stage inject.
Definition backend x:=@RadixCompactListHost.Engine (RadixCompactInstalled.label A)(base x).
Definition domain x:=@RadixCompactListHost.Engine (RadixCompactInstalled.label A)(dom x).
Definition padded x:=@RadixCompactListHost.Engine (RadixCompactInstalled.label A)(pad x).
Definition pos:=RadixCompactListHost.pos(RadixCompactInstalled.pos p).
Definition aux:=RadixCompactListHost.aux(RadixCompactInstalled.aux a).
Definition table:=RadixCompactListHost.table inject scan(RadixCompactInstalled.table mem project table_).
Lemma stage_pos x:pos(stage x)=RadixCompactListRules.pos x. Proof. apply(@RadixCompactListHost.stage_pos _ inject _ sign). Qed.
Lemma stage_hit x y g:RadixCompactListRules.table x y=Some g->table(stage x)(stage y)=Some(place stage g).
Proof. apply(@RadixCompactListHost.stage_hit _ inject scan reflect (RadixCompactInstalled.table mem project table_)). Qed.
Lemma engine_rules x y:table(backend x)(backend y)=option_map(place backend)(table_ x y).
Proof. unfold table,backend;rewrite RadixCompactListHost.base_table,RadixCompactInstalled.backend_table;destruct(table_ x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma domain_rules x y:table(domain x)(domain y)=option_map(place domain)(RadixCompactDomain.table x y).
Proof. unfold table,domain;rewrite RadixCompactListHost.base_table,(@RadixCompactInstalled.domain_table A mem project table_ reflected rules);destruct(RadixCompactDomain.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma pad_rules x y:table(padded x)(padded y)=option_map(place padded)(RadixPoolPad.table x y).
Proof. unfold table,padded;rewrite RadixCompactListHost.base_table,(@RadixCompactInstalled.pad_table A mem project table_ reflected rules);destruct(RadixPoolPad.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Theorem signature k:rules_well_formed p a table_ k->rules_well_formed pos aux table(Nat.max(Nat.max(Nat.max k 20) 12)20).
Proof. intro B;apply(@RadixCompactListHost.signature _ inject scan invert _ _ _ sign degree);eapply(@RadixCompactInstalled.signature A mem project _ _ _ inverse polar ports);exact B. Qed.
End Host.
Print Assumptions signature.
