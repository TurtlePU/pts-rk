From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactRegister RadixCompactHostBase RadixCompactInstalled RadixCompactListHost RadixCompactListRules RadixCompactDomain RadixPoolPad RadixPoolEmit.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition label:=RadixCompactRegister.label RadixRAMTreeJobUnion.label.
Definition backend:=@RadixCompactRegister.backend RadixRAMTreeJobUnion.label.
Definition native x:=backend(RadixCompactHostBase.mem x).
Definition tree x:=backend(RadixCompactHostBase.tree x).
Definition domain:=RadixCompactRegister.domain RadixCompactHostBase.mem.
Definition pad:=RadixCompactRegister.padded RadixCompactHostBase.mem.
Definition row x:=pad(RadixPoolPad.K(RadixPoolEmit.I x)).
Definition ctl:=@RadixCompactListHost.Control(RadixCompactInstalled.label RadixRAMTreeJobUnion.label).
Definition stage:=@RadixCompactRegister.stage RadixRAMTreeJobUnion.label RadixCompactHostBase.mem RadixCompactHostBase.tree.
Definition pos:=RadixCompactRegister.pos RadixRAMTreeJobUnion.pos.
Definition aux:=RadixCompactRegister.aux RadixRAMTreeJobUnion.aux.
Definition table c:=@RadixCompactRegister.table RadixRAMTreeJobUnion.label RadixCompactHostBase.mem RadixCompactHostBase.memory RadixCompactHostBase.tree RadixCompactHostBase.view(RadixRAMTreeJobUnion.table c).
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Local Arguments RadixCompactListHost.Engine {_} _.
Local Arguments RadixCompactListHost.Control {_} _.
Definition view_backend(s:label):=match s with RadixCompactListHost.Engine(RadixPoolMerge.L(RadixPoolMerge.L e))=>Some e|_=>None end.
Definition view_native(s:label):=match view_backend s with Some b=>RadixCompactHostBase.memory b|None=>None end.
Definition view_tree(s:label):=match view_backend s with Some b=>RadixCompactHostBase.view b|None=>None end.
Definition view_row(s:label):=match s with RadixCompactListHost.Engine(RadixPoolMerge.R(RadixPoolPad.K(RadixPoolEmit.I r)))=>Some r|_=>None end.
Definition view_ctl(s:label):=match s with RadixCompactListHost.Control c=>Some c|_=>None end.
Lemma native_ref s:view_native(native s)=Some s. Proof. apply RadixCompactHostBase.mem_ref. Qed.
Lemma backend_ref s:view_backend(backend s)=Some s. Proof. reflexivity. Qed.
Lemma backend_inv s k:view_backend s=Some k->backend k=s. Proof. destruct s as[[[a|b]|d]|c];try discriminate;intro E;now injection E as <-. Qed.
Lemma native_inv s k:view_native s=Some k->native k=s. Proof. unfold view_native;destruct(view_backend s)as[b|]eqn:B;try discriminate;intro E;unfold native;rewrite(@RadixCompactHostBase.mem_inv b k E);now apply backend_inv. Qed.
Lemma row_ref s:view_row(row s)=Some s. Proof. reflexivity. Qed.
Lemma row_inv s k:view_row s=Some k->row k=s. Proof. destruct s as[[e|[[b|i|d]|p]]|c];try discriminate;intro E;now injection E as <-. Qed.
Lemma ctl_ref s:view_ctl(ctl s)=Some s. Proof. reflexivity. Qed.
Lemma ctl_inv s k:view_ctl s=Some k->ctl k=s. Proof. destruct s;try discriminate;intro E;now injection E as <-. Qed.
Lemma tree_ref s:view_tree(tree s)=Some s. Proof. apply RadixCompactHostBase.tree_ref. Qed.
Lemma tree_inv s k:view_tree s=Some k->tree k=s. Proof. unfold view_tree;destruct(view_backend s)as[b|]eqn:B;try discriminate;intro E;unfold tree;rewrite(@RadixCompactHostBase.tree_inv b k E);now apply backend_inv. Qed.
Lemma backend_rules c x y:table c(backend x)(backend y)=option_map(place backend)(RadixRAMTreeJobUnion.table c x y). Proof. apply RadixCompactRegister.engine_rules. Qed.
Lemma tree_hit c x y g:RadixRAMTreeLoop.table x y=Some g->table c(tree x)(tree y)=Some(place tree g).
Proof. intro E;unfold tree;rewrite backend_rules,(@RadixCompactHostBase.tree_hit c x y g E);cbn[option_map];now rewrite place_twice. Qed.
Lemma stage_pos x:pos(stage x)=RadixCompactListRules.pos x.
Proof. apply(@RadixCompactRegister.stage_pos _ RadixCompactHostBase.mem RadixCompactHostBase.tree _ RadixCompactHostBase.mem_pos RadixCompactHostBase.tree_pos). Qed.
Lemma stage_hit c x y g:RadixCompactListRules.table x y=Some g->table c(stage x)(stage y)=Some(place stage g).
Proof. apply(@RadixCompactRegister.stage_hit _ RadixCompactHostBase.mem RadixCompactHostBase.memory RadixCompactHostBase.tree RadixCompactHostBase.view _ RadixCompactHostBase.tree_ref). Qed.
Lemma domain_rules c x y:table c(domain x)(domain y)=option_map(place domain)(RadixCompactDomain.table x y).
Proof. apply(@RadixCompactRegister.domain_rules _ RadixCompactHostBase.mem RadixCompactHostBase.memory RadixCompactHostBase.tree RadixCompactHostBase.view _ RadixCompactHostBase.mem_ref(RadixCompactHostBase.mem_rules c)). Qed.
Lemma pad_rules c x y:table c(pad x)(pad y)=option_map(place pad)(RadixPoolPad.table x y).
Proof. apply(@RadixCompactRegister.pad_rules _ RadixCompactHostBase.mem RadixCompactHostBase.memory RadixCompactHostBase.tree RadixCompactHostBase.view _ RadixCompactHostBase.mem_ref(RadixCompactHostBase.mem_rules c)). Qed.
Lemma native_rules c x y:table c(native x)(native y)=option_map(place native)(RadixRAMTrie.table x y).
Proof. unfold native;rewrite backend_rules,RadixCompactHostBase.mem_rules;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma native_pos x:pos(native x)=RadixRAMTrie.pos x. Proof. apply RadixCompactHostBase.mem_pos. Qed.
Lemma native_aux x:aux(native x)=RadixRAMTrie.aux x. Proof. apply RadixCompactHostBase.mem_aux. Qed.
Lemma tree_pos x:pos(tree x)=RadixRAMTreeLoop.pos x. Proof. apply RadixCompactHostBase.tree_pos. Qed.
Lemma tree_aux x:aux(tree x)=RadixRAMTreeLoop.aux x. Proof. apply RadixCompactHostBase.tree_aux. Qed.
Lemma domain_pos x:pos(domain x)=RadixCompactDomain.pos x. Proof. apply(@RadixCompactInstalled.domain_pos _ RadixCompactHostBase.mem _ RadixCompactHostBase.mem_pos). Qed.
Lemma pad_pos x:pos(pad x)=RadixPoolPad.pos x. Proof. apply(@RadixCompactInstalled.pad_pos _ RadixCompactHostBase.mem _ RadixCompactHostBase.mem_pos). Qed.
Lemma share x:tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.bnd(RadixRAMBindings.tr x)))=native x. Proof. unfold tree,native;now rewrite RadixCompactHostBase.share. Qed.
Theorem signature c:rules_well_formed pos aux(table c)(Nat.max(Nat.max(Nat.max(Nat.max 32(Nat.max(12+c)20))20)12)20).
Proof. unfold pos,aux,table;eapply(@RadixCompactRegister.signature _ RadixCompactHostBase.mem RadixCompactHostBase.memory RadixCompactHostBase.tree RadixCompactHostBase.view _ _ _
 RadixCompactHostBase.mem_inv RadixCompactHostBase.mem_pos RadixCompactHostBase.mem_aux RadixCompactHostBase.tree_inv RadixCompactHostBase.tree_pos RadixCompactHostBase.tree_aux);
 apply RadixRAMTreeJobUnion.signature. Qed.
Print Assumptions signature.
