From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals NetAdd NetWords Framing RecordCodec CompactRecords ClosedTarget.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
Import ListNotations.
Set Implicit Arguments.

(** In reverse preorder the right boundary of a binder is encountered first.
    The two shift events therefore have the inverse meanings during scanning. *)
Inductive form:Set:=Rank|Global|Index(mark:bool)|Operator(op:ClosedTarget.op).
Inductive event:Set:=Atom(k:form)(v:list bool)|Move(enter:bool).
Definition atomic mark s:=match F.tag_of s with rGlobal _=>Global|rVar _=>Index mark|_=>Rank end.
Definition operator s:=match F.tag_of s with rLam=>lam_tag|rApp=>app_tag|_=>prod_tag end.
Definition binding mark (op:ClosedTarget.op):=match op with app_tag=>false|_=>mark end.
Fixpoint emit(b:bool)(x:ast)(xs:list event):list event:=match x with
 |N0 s v=>Atom(atomic b s)v::xs
 |N2 s v l r=>let o:=operator s in let left:=emit b l(Atom(Operator o)v::xs)in
   if binding b o then Move false::emit b r(Move true::left)else emit b r left
 |_=>xs end.
Fixpoint forest(ps:list picked)(xs:list event):list event:=match ps with
 |[]=>xs|(b,x)::tl=>forest tl(emit b x xs)end.
Definition one(k:nat)(f:form)(v:list bool):token:=let n:=NetAdd.number v in match f with
 |Rank=>rank_token n|Global=>global_token(S n)|Index false=>index_token n
 |Index true=>match Nat.compare n k with Eq=>global_token 0|Lt=>index_token n|Gt=>index_token(pred n)end
 |Operator op=>binary_token op end.
Fixpoint read_rev(es:list event)(k:nat)(out:list token):nat*list token:=match es with
 |[] =>(k,out)|Move true::tl=>read_rev tl(pred k)out|Move false::tl=>read_rev tl(S k)out
 |Atom a v::tl=>read_rev tl k(one k a v::out)end.
Definition mark_at (b:bool) k t:=if b then AdaptiveMarker.mark k t else AdaptiveMarker.embed t.
Lemma atom_code s v t:S.scope_tag(s,v)=t->match t with
 |rSort n=>forall b,atomic b s=Rank /\NetAdd.number v=n|rGlobal n=>forall b,atomic b s=Global /\NetAdd.number v=n
 |rVar n=>forall b,atomic b s=Index b /\NetAdd.number v=n
 |rPi=>operator s=prod_tag|rLam=>operator s=lam_tag|rApp=>operator s=app_tag|_=>True end.
Proof. unfold S.scope_tag,atomic,operator;cbn [fst snd];destruct(F.tag_of s);cbn [load_arg];try destruct(NetAdd.number v=?0);intros <-;auto. Qed.
Lemma tokens_of_raw t:forall x,logical x=CompactRecords.raw_node t->forall b k xs out,
 read_rev(emit b x xs)k out=read_rev xs k(prefix(mark_at b k t)++out).
Proof.
 induction t as [n|i|i|op l IHl r IHr];intros x H b k xs out;destruct x;cbn [logical CompactRecords.raw_node]in H;try discriminate.
 all:try (injection H as E;pose proof(@atom_code _ _ _ E b)as [U V];rewrite <-V;cbn [emit];rewrite U;destruct b;
 cbn [one read_rev prefix mark_at AdaptiveMarker.mark AdaptiveMarker.embed];try destruct(NetAdd.number v ?= k);reflexivity).
 destruct op;injection H as O L R0;
 pose proof(@atom_code _ _ _ O)as Op;cbn [emit];rewrite Op;destruct b;
 cbn [binding read_rev Nat.pred mark_at AdaptiveMarker.mark AdaptiveMarker.embed under prefix]in *;
 rewrite (IHr _ R0);cbn [read_rev Nat.pred];rewrite (IHl _ L);
 cbn [read_rev Nat.pred mark_at AdaptiveMarker.mark AdaptiveMarker.embed under prefix one];rewrite app_assoc;reflexivity.
Qed.
Theorem tokens_of_forest xs ts:Forall2 meaning xs ts->forall es tail,
 read_rev(forest xs es)0 tail=read_rev es 0(flat_map prefix ts++tail).
Proof. induction 1 as [|[b x] t xs ts [r [E ->]] Align IH];intros;[reflexivity|].
 cbn [forest fst snd flat_map]in *;rewrite IH,(@tokens_of_raw r x E);cbn [mark_at];rewrite app_assoc;reflexivity. Qed.
Print Assumptions tokens_of_forest.
