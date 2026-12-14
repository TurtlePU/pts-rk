From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU Intervals ClosedTarget CompactMachine CompactScope CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents.
From PTSrk.ExplicitPTS.research Require RadixArgumentCompile RadixArgumentRead RadixOperandTokenMachine.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C:=RadixArgumentCompile. Module E:=RadixArgumentRead. Module L:=RadixArgumentLayout. Module M:=RadixOperandTokenMachine.
Definition valid_atom src a:=match a with L.Sort n|L.Index n|L.Global n=>n<2^src end.
Fixpoint valid src e:Prop:=match e with L.Leaf a=>valid_atom src a|L.Fork _ l r=>valid src l /\valid src r|L.Owner _ x=>valid src x end.
Fixpoint fits src c:Prop:=match c with occurrence t=>match t with index n|symbol n=>n<2^src|_=>False end|sort_code n=>n<2^src
 |product_code l r|lambda_code l _ r|application_code _ _ l r|cast_code l r _ _=>fits src l /\fits src r
 |use_code n r=>n<2^src /\fits src r end.
Fixpoint file_fits src f:Prop:=match f with empty_lib=>True|next_entry prev c _=>fits src c /\file_fits src prev end.
Lemma payload_fit s bs t src:S.scope_tag(s,bs)=t->length bs=src->match t with Framing.eSort n|Framing.eVar n|Framing.eGlobal n|Framing.eUse n=>n<2^src|_=>True end.
Proof. intros Tag <-;pose proof(@C.loaded _ _ _ Tag)as E0;destruct t;try exact I;rewrite <-E0;apply word_range. Qed.
Lemma bounds_code {A:Set} c src:forall x,logical x=CompactRecords.proof_node c->T.width_ok src(@drawing A x)->L.legal c->fits src c.
Proof. induction c;intros x H W0 L0;try destruct name;cbn [L.legal]in L0;try contradiction;
 destruct x;cbn [logical CompactRecords.proof_node]in H;try discriminate;injection H as H;
 C.children_width W0;cbn [fits];repeat match goal with W:_ /\ _|-_=>destruct W end;try split;eauto;
 exact(@payload_fit _ _ _ _ H WordLength). Qed.
Lemma bounds_file {A:Set} f src:forall x,logical x=CompactRecords.library_node f->T.width_ok src(@drawing A x)->L.legal_file f->file_fits src f.
Proof. induction f;intros x H Wd L0;[exact I|];destruct x;cbn [logical CompactRecords.library_node]in H;try discriminate;
 injection H as Tag Old Proof Ty;C.children_width Wd;cbn [L.legal_file]in L0;destruct L0;split;eauto using bounds_code. Qed.
Lemma main_fit src c:fits src c->forall i,valid src(L.main c i).
Proof. induction c;intros L0 i;cbn [fits]in L0;cbn [L.main L.head valid valid_atom];try destruct name;cbn in *;
 try contradiction;intuition. Qed.
Lemma side_fit src c:fits src c->forall i a,Forall(valid src)a->Forall(valid src)(L.side c i a).
Proof. induction c;intros L0 i a0 F0;cbn [fits]in L0;cbn [L.side];intuition auto using main_fit. Qed.
Theorem all_fit src f:file_fits src f->forall i a,Forall(valid src)a->Forall(valid src)(L.roots f i a).
Proof. induction f;intros L0 i a F0;cbn [L.roots];cbn [file_fits]in L0;intuition auto using main_fit,side_fit. Qed.
Lemma read src e:valid src e->forall es ts,read_rev(E.emit src e es)0 ts=read_rev es 0(prefix(L.term e)++ts).
Proof. induction e;intros Fit es ts;cbn [E.emit];cbn [valid]in Fit.
 - destruct a;cbn [valid_atom]in Fit;cbn [E.atomic read_rev one L.term L.atom_tree prefix List.app];rewrite digits_number by assumption;reflexivity.
 - destruct Fit as [F G];rewrite IHe2,IHe1 by assumption;cbn [read_rev one L.term prefix List.app];rewrite app_assoc;reflexivity.
 - exact(IHe Fit es ts).
Qed.
Lemma text src rs:Forall(valid src)rs->forall es ts,read_rev(E.all_events src rs es)0 ts=read_rev es 0(L.text rs++ts).
Proof. induction 1;intros;[reflexivity|cbn [E.all_events];rewrite IHForall,read by assumption;
 change(L.text(x::l))with(prefix(L.term x)++L.text l);rewrite app_assoc;reflexivity]. Qed.
Lemma single_safe w src e:src<=w->forall es,M.safe w es 0->M.safe w(E.emit src e es)0.
Proof. induction e;intros K es S0;cbn [E.emit].
 - destruct a;cbn [E.atomic M.safe];rewrite digits_length;auto.
 - apply IHe2;[exact K|apply IHe1;[exact K|split;[cbn;lia|exact S0]]].
 - apply IHe;auto. Qed.
Lemma forest_safe w src rs:src<=w->forall es,M.safe w es 0->M.safe w(E.all_events src rs es)0.
Proof. induction rs;cbn [E.all_events];intros K es S0;[exact S0|apply IHrs;[exact K|apply single_safe;auto]]. Qed.
Lemma code_volume c:forall p a,E.mass(L.main c p)+E.volume(L.side c p a)<=3*L.proof_size c+E.volume a.
Proof.
 induction c;intros p a0;cbn [L.main L.side E.mass];unfold L.proof_size in *;try destruct name;cbn [CompactRecords.proof_node CompactRecords.nodes]in *;try lia.
 all:repeat match goal with IH:forall p a,E.mass(L.main ?c p)+E.volume(L.side ?c p a)<=_ |-context[L.side ?c ?j ?a]=>specialize(IH j a)end.
 all:unfold E.volume in *;cbn [fold_right]in *;lia.
Qed.
Lemma file_volume f:forall p a,E.volume(L.roots f p a)<=3*L.lib_size f+E.volume a.
Proof. induction f;intros p a;[cbn [L.roots];unfold L.lib_size;cbn;lia|].
 cbn [L.roots];change(E.volume(L.main proof(S p+L.lib_size f)::L.side proof(S p+L.lib_size f)(L.roots f(S p)a)))with
 (E.mass(L.main proof(S p+L.lib_size f))+E.volume(L.side proof(S p+L.lib_size f)(L.roots f(S p)a)));
 pose proof(code_volume proof(S p+L.lib_size f)(L.roots f(S p)a));specialize(IHf(S p)a);
 unfold L.lib_size,L.proof_size in *;cbn [CompactRecords.library_node CompactRecords.nodes]in *;lia. Qed.
Print Assumptions text.
