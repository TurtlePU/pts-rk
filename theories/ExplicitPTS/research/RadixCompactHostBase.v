From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeJobUnion RadixRAMTreeUnion RadixRAMTreeReclaim RadixRAMTreeLoop RadixPositiveErase RadixPoolMerge RadixOrdinaryJobHost.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Arguments RadixPoolMerge.L {_ _} _.
Local Arguments RadixPoolMerge.R {_ _} _.
Local Arguments RadixPositiveErase.Old {_} _.
Definition mem s:=RadixRAMTreeJobUnion.before(RadixOrdinaryJobHost.native_mem s).
Definition memory (s:RadixRAMTreeJobUnion.label):=match s with RadixPoolMerge.L b=>RadixOrdinaryJobHost.view_mem b|_=>None end.
Lemma mem_ref s:memory(mem s)=Some s. Proof. apply RadixOrdinaryJobHost.mem_ref. Qed.
Lemma mem_inv q s:memory q=Some s->mem s=q.
Proof. destruct q as[b|q];try discriminate;intro E;unfold mem;rewrite(@RadixOrdinaryJobHost.mem_inv b s E);reflexivity. Qed.
Lemma mem_pos x:RadixRAMTreeJobUnion.pos(mem x)=RadixRAMTrie.pos x. Proof. reflexivity. Qed.
Lemma mem_aux x:RadixRAMTreeJobUnion.aux(mem x)=RadixRAMTrie.aux x. Proof. reflexivity. Qed.
Lemma mem_rules c x y:RadixRAMTreeJobUnion.table c(mem x)(mem y)=option_map(place mem)(RadixRAMTrie.table x y).
Proof. unfold mem;rewrite RadixRAMTreeJobUnion.job_rules,RadixOrdinaryJobHost.mem_table;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Definition tree s:=RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.right(RadixRAMTreeReclaim.lift s)).
Definition vj:=RadixPoolMerge.view RadixRAMTreeJobUnion.secondary RadixRAMTreeJobUnion.pview RadixRAMTreeJobUnion.sview.
Definition vt:=RadixPoolMerge.view RadixRAMTreeUnion.b RadixRAMTreeUnion.av RadixRAMTreeUnion.bv.
Definition view x:=match vj x with Some j=>match vt j with Some(RadixRAMTreeReclaim.Old(RadixPositiveErase.Old t))=>Some t|_=>None end|None=>None end.
Lemma jref x:vj(RadixRAMTreeJobUnion.after x)=Some x.
Proof. apply(@RadixPoolMerge.seen _ _ _ RadixRAMTreeJobUnion.primary RadixRAMTreeJobUnion.secondary RadixRAMTreeJobUnion.pview RadixRAMTreeJobUnion.sview RadixRAMTreeJobUnion.pref RadixRAMTreeJobUnion.sinv). Qed.
Lemma jinv s x:vj s=Some x->RadixRAMTreeJobUnion.after x=s.
Proof. apply(@RadixPoolMerge.own _ _ _ RadixRAMTreeJobUnion.primary RadixRAMTreeJobUnion.secondary RadixRAMTreeJobUnion.pview RadixRAMTreeJobUnion.sview RadixRAMTreeJobUnion.pinv RadixRAMTreeJobUnion.sref). Qed.
Lemma tref x:vt(RadixRAMTreeUnion.right x)=Some x.
Proof. apply(@RadixPoolMerge.seen _ _ _ RadixRAMTreeUnion.a RadixRAMTreeUnion.b RadixRAMTreeUnion.av RadixRAMTreeUnion.bv RadixRAMTreeUnion.ra RadixRAMTreeUnion.ib). Qed.
Lemma tinv s x:vt s=Some x->RadixRAMTreeUnion.right x=s.
Proof. apply(@RadixPoolMerge.own _ _ _ RadixRAMTreeUnion.a RadixRAMTreeUnion.b RadixRAMTreeUnion.av RadixRAMTreeUnion.bv RadixRAMTreeUnion.ia RadixRAMTreeUnion.rb). Qed.
Lemma tree_ref x:view(tree x)=Some x. Proof. unfold view,tree;now rewrite jref,tref. Qed.
Lemma tree_inv s x:view s=Some x->tree x=s.
Proof. unfold view;destruct(vj s)as[u|]eqn:A;try discriminate;destruct(vt u)as[[[v|z]| |b]|]eqn:B;try discriminate;intro E;injection E as <-;unfold tree;rewrite(@tinv u (RadixRAMTreeReclaim.lift v) B);now apply jinv. Qed.
Lemma tree_pos x:RadixRAMTreeJobUnion.pos(tree x)=RadixRAMTreeLoop.pos x. Proof. unfold tree;rewrite RadixRAMTreeJobUnion.sign,RadixRAMTreeUnion.right_pos;reflexivity. Qed.
Lemma tree_aux x:RadixRAMTreeJobUnion.aux(tree x)=RadixRAMTreeLoop.aux x. Proof. unfold tree;rewrite RadixRAMTreeJobUnion.arity,RadixRAMTreeUnion.right_aux;reflexivity. Qed.
Lemma share s:tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.bnd(RadixRAMBindings.tr s)))=mem s.
Proof. unfold tree;change(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.right(RadixRAMTreeUnion.b s))=mem s);
 rewrite <-RadixRAMTreeJobUnion.mem_secondary;unfold RadixRAMTreeJobUnion.after,RadixPoolMerge.joinr;now rewrite RadixRAMTreeJobUnion.sref. Qed.
Lemma tree_hit c x y g:RadixRAMTreeLoop.table x y=Some g->RadixRAMTreeJobUnion.table c(tree x)(tree y)=Some(place tree g).
Proof. intro E;replace(place tree g)with(place RadixRAMTreeJobUnion.after(place RadixRAMTreeUnion.right(place RadixRAMTreeReclaim.lift g)))by(now rewrite !place_twice);unfold tree;apply RadixRAMTreeJobUnion.backend_hit;rewrite RadixRAMTreeUnion.right_rules,RadixRAMTreeReclaim.base_rules,E;reflexivity. Qed.
