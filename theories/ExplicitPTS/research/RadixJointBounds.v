From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector Intervals PRAMNames Framing ClosedTarget CompactMachine CompactScope CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixArgumentWidths RadixOperandTokenSafe RadixJointInput RadixOperands RadixCatalog AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixJointInput. Module L:=RadixArgumentLayout. Module A:=RadixArgumentWidths. Module B:=RadixOperandTokenSafe.
Definition forest lib:=map L.term(J.args lib)++RadixOperands.file_operands lib++[AdaptiveMarker.marker].
Lemma forest_text lib:flat_map prefix(forest lib)=J.tokens lib.
Proof. unfold forest,J.tokens,J.operands,RadixCatalog.catalog_text,L.text;
 rewrite !flat_map_app;rewrite flat_map_concat_map,map_map,<-flat_map_concat_map;cbn [flat_map];now rewrite app_nil_r. Qed.
Lemma tokens_length lib:length(J.tokens lib)<=3*L.lib_size lib+1.
Proof. unfold J.tokens,J.operands,J.args,RadixCatalog.catalog_text;rewrite !length_app,L.text_length,RadixCatalog.flat_prefix_length;
 pose proof(L.file_budget lib 0 [])as A0;cbn [L.total fold_right]in A0;pose proof(RadixOperands.file_operand_budget lib)as O0;
 pose proof(CompactRecords.file_length lib)as F0;unfold L.lib_size in *;change(length(prefix AdaptiveMarker.marker))with 1;lia. Qed.
Theorem token_space w lib:2*L.lib_size lib<=2^w->length(J.tokens lib)<2^(S(S w)).
Proof. intros M;pose proof(tokens_length lib);assert(2^w<>0)by(apply Nat.pow_nonzero;lia);cbn [Nat.pow];lia. Qed.
Definition small w t:=token_word t<2^(S(S w)).
Fixpoint raw_fit src t:Prop:=match t with rank n|index n|symbol n=>n<2^src|ClosedTarget.node _ l r=>raw_fit src l /\raw_fit src r end.
Lemma native_raw src t:forall x,logical x=CompactRecords.raw_node t->B.uniform src x->raw_fit src t.
Proof. induction t;intros x H U;destruct x;cbn [logical CompactRecords.raw_node]in H;try discriminate;injection H as Tag;
 cbn [B.uniform]in U;cbn [raw_fit];try solve[destruct U as [Y [G K]];split;eauto].
 all:pose proof(@atom_code _ _ _ Tag false)as [_ E];rewrite <-E;eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]. Qed.
Lemma number_small w p t:p<2^w->t<4->4*p+t<2^(S(S w)).
Proof. cbn [Nat.pow];lia. Qed.
Lemma tag_small w op:2<=w->small w(binary_token op).
Proof. intro Fit;assert(2^2<=2^w)by(apply Nat.pow_le_mono_r;lia);destruct op;unfold small;cbn [token_word];apply number_small;cbn in *;lia. Qed.
Lemma rank_small w n:n<2^w->small w(rank_token n).
Proof. unfold small;cbn [token_word Nat.pow];lia. Qed.
Lemma global_small w n:n<2^w->small w(global_token n).
Proof. intro Fit;apply number_small;lia. Qed.
Lemma index_small w n:n<2^w->small w(index_token n).
Proof. intro Fit;apply number_small;lia. Qed.
Lemma fits_embed w src t:src<w->2<=w->raw_fit src t->Forall(small w)(prefix(AdaptiveMarker.embed t)).
Proof. intros Gap W0;assert(C:2^src<2^w)by(apply Nat.pow_lt_mono_r;lia);induction t;
 cbn [raw_fit AdaptiveMarker.embed prefix];intros Raw;constructor;auto using tag_small,rank_small,index_small,global_small;
 try solve[apply rank_small||apply index_small||apply global_small;lia];apply Forall_app;intuition. Qed.
Lemma fits_mark w src t:src<w->2<=w->raw_fit src t->forall k,Forall(small w)(prefix(AdaptiveMarker.mark k t)).
Proof. intros Gap W0;assert(C:2^src<2^w)by(apply Nat.pow_lt_mono_r;lia);induction t;
 cbn [raw_fit AdaptiveMarker.mark AdaptiveMarker.embed prefix];intros Raw h;try destruct(k?=h);
 cbn [AdaptiveMarker.marker prefix];constructor;auto using tag_small;
 try solve[apply rank_small||apply index_small||apply global_small;lia];apply Forall_app;intuition. Qed.
Lemma operand_words w src ps ts:src<w->2<=w->Forall2 meaning ps ts->Forall(fun p=>B.uniform src(snd p))ps->
 Forall(small w)(flat_map prefix ts).
Proof. intros Gap W0 H;induction H as[|[b x]t ps ts [r [R ->]]Aligned IH];intros Ws;[constructor|].
 inversion Ws;subst;cbn [flat_map];apply Forall_app;split;[cbn [fst snd]in *;destruct b;
 [apply(@fits_mark w src r)|apply(@fits_embed w src r)];auto;eapply native_raw;eassumption|apply IH;assumption]. Qed.
Lemma argument_words w src e:src<w->2<=w->A.valid src e->Forall(small w)(prefix(L.term e)).
Proof. intros Gap W0;assert(C:2^src<2^w)by(apply Nat.pow_lt_mono_r;lia);induction e;intros Valid.
 - destruct a;cbn [A.valid A.valid_atom]in Valid;cbn [L.term L.atom_tree prefix]. all:constructor;[apply rank_small||apply global_small||apply index_small;lia|constructor].
 - cbn [L.term prefix];constructor;[apply tag_small;assumption|];apply Forall_app;cbn [A.valid]in Valid;intuition.
 - apply IHe,Valid.
Qed.
Theorem tokens_fit {U:Set} w src pt lib:T.represents pt(CompactRecords.library_node lib)->T.width_ok src(pt:RAMPortGraph.term T.label U)->
 scoped_file lib=true->src<w->2<=w->Forall(small w)(J.tokens lib).
Proof. intros Shape Wd Scope Gap Two;destruct(complete Shape)as [x[-> Eq]];unfold J.tokens,J.operands,J.args,RadixCatalog.catalog_text;
 apply Forall_app;split.
 - assert(G:Forall(A.valid src)(L.roots lib 0 []))by(apply A.all_fit;[eapply A.bounds_file;[exact(eq_sym Eq)|exact Wd|exact(L.file_legal lib Scope)]|constructor]).
   induction G;[constructor|];cbn [L.text flat_map];apply Forall_app;split;[exact(@argument_words w src x0 Gap Two H)|exact IHG].
 - apply Forall_app;split.
   + eapply (@operand_words w src(choose File x []));[assumption|assumption|apply selected_operands;exact(eq_sym Eq)|].
     apply B.selected_width;[apply(@B.shape_width U x src src Wd);lia|constructor].
   + cbn [AdaptiveMarker.marker prefix];constructor;[apply global_small;assert(2^w<>0)by(apply Nat.pow_nonzero;lia);lia|constructor].
Qed.
Print Assumptions tokens_fit.
