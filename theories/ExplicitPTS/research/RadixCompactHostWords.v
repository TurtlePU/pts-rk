From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactHost RadixCompactHostBase RadixCompactDomainDispatch RadixRAMTreeRuns RadixRAMTreeJobUnion RadixOrdinaryJobHost RadixOrdinaryPiSteps RadixCompactPadUnion RadixCompactDomainRun RadixPoolPad RadixPoolEmit RadixPoolQuery RadixPoolSteps RadixPositionScan.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label.
Local Notation native:=RadixCompactHost.native.
Local Notation tree:=RadixCompactHost.tree.
Local Notation dom:=RadixCompactHost.domain.
Local Notation pad:=RadixCompactHost.pad.
Definition job x:=RadixCompactHost.backend(RadixRAMTreeJobUnion.before x).
Definition word {U:Set} w:=rename native(@RadixRAMTrie.word U w).
Definition store {U:Set} t:=rename native(@RadixRAMTrie.store U t).
Lemma ext {A B U:Set}(i j:A->B)(E:forall a,i a=j a)(t:term A U):rename i t=rename j t.
Proof. induction t using terms;cbn;[reflexivity|rewrite E;f_equal;match goal with Hyp:Forall _ _|-_=>induction Hyp;cbn;congruence end]. Qed.
Lemma job_rules c x y:RadixCompactHost.table c(job x)(job y)=option_map(place job)(RadixOrdinaryJobHost.table x y).
Proof. unfold job;rewrite RadixCompactHost.backend_rules,RadixRAMTreeJobUnion.job_rules;destruct(RadixOrdinaryJobHost.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma job_pos x:RadixCompactHost.pos(job x)=RadixOrdinaryJobHost.pos x. Proof. reflexivity. Qed.
Lemma listen x:tree(RadixRAMTreeLoop.ord x)=job(RadixOrdinaryJobHost.Ord x).
Proof. unfold tree,RadixCompactHostBase.tree,job;rewrite <-RadixRAMTreeJobUnion.ord_secondary;unfold RadixRAMTreeJobUnion.after,RadixPoolMerge.joinr;now rewrite RadixRAMTreeJobUnion.sref. Qed.
Lemma job_word {U:Set} w:rename job(@RadixOrdinaryPiSteps.word U w)=word w.
Proof. unfold word,RadixOrdinaryPiSteps.word;now rewrite rename_twice. Qed.
Lemma job_store {U:Set} t:rename job(@RadixOrdinaryPiSteps.store U t)=store t.
Proof. unfold store,RadixOrdinaryPiSteps.store;now rewrite rename_twice. Qed.
Lemma tree_word {U:Set} w:rename tree(@RadixRAMTreeLoop.word U w)=word w.
Proof. rewrite <-RadixRAMTreeRuns.tw,rename_twice;apply ext,RadixCompactHost.share. Qed.
Lemma tree_store {U:Set} t:rename tree(@RadixRAMTreeLoop.store U t)=store t.
Proof. rewrite RadixRAMTreeRuns.loop_store;unfold RadixRAMTreeRuns.mem;rewrite rename_twice;apply ext,RadixCompactHost.share. Qed.
Lemma dom_word {U:Set} w:rename dom(@RadixCompactDomainRun.word U w)=word w.
Proof. unfold RadixCompactDomainRun.word,word;rewrite rename_twice;apply ext;intro x;reflexivity. Qed.
Lemma dom_store {U:Set} t:rename dom(@RadixCompactDomainRun.store U t)=store t.
Proof. unfold RadixCompactDomainRun.store,store;rewrite rename_twice;apply ext;intro x;reflexivity. Qed.
Lemma pad_word {U:Set} w:rename pad(@RadixPoolPad.word U w)=word w.
Proof. unfold RadixPoolPad.word,RadixPoolEmit.word,RadixPoolQuery.key,RadixPositionScan.memword,word;rewrite !rename_twice;apply ext;intro x;reflexivity. Qed.
Lemma pad_store {U:Set} t:rename pad(@RadixPoolPad.store U t)=store t.
Proof. unfold RadixPoolPad.store,RadixPoolEmit.store,RadixPoolSteps.mstore,RadixPositionScan.store,store;rewrite !rename_twice;apply ext;intro x;reflexivity. Qed.
Lemma wired_word {A U:Set}(wire:A->term H U)w:sub_term wire(rename tree(@RadixRAMTreeLoop.word A w))=word w.
Proof. pose proof(@RadixCompactDomainDispatch.word_g H dom A U w wire)as G;unfold RadixCompactDomainDispatch.word in G;rewrite !dom_word in G;now rewrite tree_word. Qed.
Lemma wired_store {A U:Set}(wire:A->term H U)t:sub_term wire(rename tree(@RadixRAMTreeLoop.store A t))=store t.
Proof. pose proof(@RadixCompactDomainDispatch.store_g H dom A U t wire)as G;unfold RadixCompactDomainDispatch.store in G;rewrite !dom_store in G;now rewrite tree_store. Qed.
Definition dispatch s:=tree(RadixRAMTreeLoop.Old s).
Lemma dispatch_word {A U:Set}(wire:A->term H U)w:sub_term wire(rename dispatch(@RadixRAMDispatch.word A w))=word w.
Proof. pose proof(wired_word wire w)as E;unfold RadixRAMTreeLoop.word in E;now rewrite rename_twice in E. Qed.
Lemma dispatch_store {A U:Set}(wire:A->term H U)t:sub_term wire(rename dispatch(@RadixRAMDispatch.store A t))=store t.
Proof. pose proof(wired_store wire t)as E;unfold RadixRAMTreeLoop.store in E;now rewrite rename_twice in E. Qed.
Lemma dispatch_pos x:RadixCompactHost.pos(dispatch x)=RadixRAMDispatch.pos x. Proof. apply RadixCompactHost.tree_pos. Qed.
Lemma dispatch_hit c x y g:RadixRAMDispatch.table x y=Some g->RadixCompactHost.table c(dispatch x)(dispatch y)=Some(place dispatch g).
Proof. intro P;replace(place dispatch g)with(place tree(place RadixRAMTreeLoop.Old g))by(now rewrite place_twice);apply RadixCompactHost.tree_hit;rewrite RadixRAMTreeLoop.inherited,P;reflexivity. Qed.
Print Assumptions tree_store.
