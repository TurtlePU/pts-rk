From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactRecords CompactMachine Framing RAMInput NetAdd Intervals.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixArgumentWidths RadixArgumentSites RadixArgumentRead RadixOperandOwner RadixJointBounds.
Import ListNotations.
Set Implicit Arguments.
Module L:=RadixArgumentLayout.
Definition count x:=CompactRecords.nodes(logical x).
Definition atom_of s:=match F.tag_of s with rGlobal _=>L.Global|rVar _=>L.Index|_=>L.Sort end.
Definition op_of s:=match F.tag_of s with rLam=>lam_tag|rApp=>app_tag|_=>prod_tag end.
(** Embed the entire decoded record tree in a binary tree. Every original
    record receives an address. The binary skeleton outside raw fields only
    connects the fields, and unary source records may own the same position. *)
Fixpoint project x i:=L.Owner i(match x with
 |N0 s v=>L.Leaf(atom_of s(number v))
 |N1 _ _ a=>project a(S i)
 |N2 s _ a b=>L.Fork(op_of s)(project a(S i))(project b(S i+count a))
 |N3 s _ a b c=>L.Fork(op_of s)(project a(S i))(L.Fork prod_tag(project b(S i+count a))(project c(S i+count a+count b)))
 |N4 s _ a b c d=>L.Fork(op_of s)(project a(S i))(L.Fork prod_tag(project b(S i+count a))
     (L.Fork prod_tag(project c(S i+count a+count b))(project d(S i+count a+count b+count c))))end).
Definition typed_atom s v t:=match t with rSort n=>atom_of s(number v)=L.Sort n
 |rGlobal n=>atom_of s(number v)=L.Global n|rVar n=>atom_of s(number v)=L.Index n|_=>True end.
Lemma scalar s v t:S.scope_tag(s,v)=t->typed_atom s v t.
Proof. intros <-;unfold typed_atom,atom_of,S.scope_tag;cbn [fst snd];destruct(F.tag_of s);cbn[RecordCodec.load_arg];try destruct(number v=?0);auto. Qed.
Lemma operator s v t:S.scope_tag(s,v)=t->match t with rPi=>op_of s=prod_tag|rLam=>op_of s=lam_tag|rApp=>op_of s=app_tag|_=>True end.
Proof. intros <-;unfold op_of,S.scope_tag;cbn[fst snd];destruct(F.tag_of s);cbn[RecordCodec.load_arg];try destruct(number v=?0);auto. Qed.
Theorem ordinary t:forall x i,logical x=CompactRecords.raw_node t->L.term(project x i)=AdaptiveMarker.embed t.
Proof. induction t as[n|n|n|op l IHl r IHr];intros x i H;destruct x;cbn[logical CompactRecords.raw_node]in H;try discriminate;injection H as Tag.
 1-3:pose proof(scalar _ _ Tag)as F0;cbn [typed_atom]in F0;cbn [project L.term];rewrite F0;reflexivity.
 destruct op;pose proof(operator _ _ Tag)as F0;cbn[project L.term];rewrite F0,IHl,IHr by assumption;reflexivity. Qed.
Definition components x i:=match x with N0 _ _=>[]|N1 _ _ a=>[(a,S i)]|N2 _ _ a b=>[(a,S i);(b,S i+count a)]
 |N3 _ _ a b c=>[(a,S i);(b,S i+count a);(c,S i+count a+count b)]
 |N4 _ _ a b c d=>[(a,S i);(b,S i+count a);(c,S i+count a+count b);(d,S i+count a+count b+count c)]end.
Inductive below:ast->nat->ast->nat->Prop:=here x i:below x i x i
 |under x i y j z k:In(y,j)(components x i)->below y j z k->below x i z k.
Lemma owner x i y j:below x i y j->L.owns j(project y j)(project x i).
Proof. induction 1.
 - destruct x;eapply L.here;reflexivity.
 - destruct x;cbn [components]in H;repeat destruct H as[E|H];try contradiction;injection E as <- <-;cbn[project];apply L.in_owner;
 first[exact IHbelow|apply L.left;exact IHbelow|apply L.right;exact IHbelow|apply L.right,L.left;exact IHbelow|apply L.right,L.right;exact IHbelow|apply L.right,L.right,L.left;exact IHbelow|apply L.right,L.right,L.right;exact IHbelow]. Qed.
Theorem ordinary_address x i y j t:below x i y j->logical y=CompactRecords.raw_node t->exists slot,
 In(j,slot)(L.locate(project x i)0) /\nth_error(RadixInternBank.roots(L.term(project x i)))slot=Some(AdaptiveMarker.embed t).
Proof. intros At Raw;destruct(RadixArgumentSites.owned_root(owner At)0)as[k[K E]];exists k;rewrite(ordinary _ _ _ Raw)in E;auto. Qed.
Lemma width w x:RadixOperandTokenSafe.uniform w x->forall i,RadixArgumentWidths.valid w(project x i).
Proof. induction x;intros U i;cbn[RadixOperandTokenSafe.uniform]in U;cbn[project RadixArgumentWidths.valid];try solve[intuition eauto].
 unfold atom_of;destruct(F.tag_of s);cbn[RadixArgumentWidths.valid_atom]. all:eapply Nat.lt_le_trans;[apply NetALU.word_range|apply Nat.pow_le_mono_r;lia]. Qed.
Fixpoint leaf_count x:=match x with N0 _ _=>1|N1 _ _ a=>leaf_count a|N2 _ _ a b=>leaf_count a+leaf_count b
 |N3 _ _ a b c=>leaf_count a+leaf_count b+leaf_count c|N4 _ _ a b c d=>leaf_count a+leaf_count b+leaf_count c+leaf_count d end.
Lemma size x:forall i,S(L.tokens(project x i))=2*leaf_count x.
Proof. induction x;intro i;cbn [project leaf_count];unfold L.tokens in *;cbn [L.term ClosedTarget.size];try destruct(atom_of s(number v));cbn[L.atom_tree ClosedTarget.size];try lia;
 repeat match goal with IH:forall k,S(ClosedTarget.size(L.term(project ?t k)))=_ |-context[L.term(project ?t ?k)]=>specialize(IH k) end;lia. Qed.
Lemma leaves x:leaf_count x<=count x.
Proof. induction x;cbn [leaf_count];unfold count in *;cbn[logical CompactRecords.nodes];lia. Qed.
Print Assumptions ordinary_address.
