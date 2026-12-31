From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetGates PRAMGeneratorMachine RAMScalarKernel.
Import ListNotations.

(** Weight zero on constructors and arbitrary weights on boundary wires
    count uses of an external root independently of its attached graph.
    Charging one per constructor also bounds disposal and allocation. *)
Section Weight.
Variable (u:nat) (wire:nat->nat).
Fixpoint term t:=match t with
 |Wire i=>wire i|Nil|Blank=>u|NetWords.Bit _ x|Leaf x|LastFrame x=>u+term x
 |Cell x y|Fork x y|LeftFrame x y=>u+term x+term y|RightFrame x y z=>u+term x+term y+term z end.
Fixpoint roots xs:=match xs with []=>u|x::ys=>u+term x+roots ys end.
Definition post_args p:=match p with
 |Divide x y|TagChildren _ x y|MulCopies x y|MulNext x y|BroadcastBoth x y|UnwrapBoth x y|EnumerateBoth x y=>term x+term y
 |Restore x|Rejoin x|Keep x|Marked x|Propagated x|StoreValue x|ContinueTest _ x|Fetched x=>term x
 |_=>0 end.
Fixpoint job t:=match t with Done xs=>u+roots xs|Job _ x ys=>u+term x+roots ys
 |Wait p t=>u+post_args p+job t|Join _ a b=>u+job a+job b|Waiting _ a b=>u+roots a+job b end.
Definition pending k:=match k with result=>u|counted x|expanded x=>u+term x
 |split_root st|normalized st=>u+roots st|copy_candidate n st|choose_digit n st=>u+term n+roots st
 |multiply_candidate x n st|compare_candidate x n st=>u+term x+term n+roots st end.
Definition weight s:=match s with out x=>u+term x|count_bits x y|expand x y=>u+term x+term y
 |down x st|up x st=>u+term x+roots st|compute k t=>u+pending k+job t end.
End Weight.

Definition bit_head t:=match t with Nil|NetWords.Bit _ _=>True|_=>False end.
Definition low_pair t:=match t with Nil=>True|NetWords.Bit _ x=>bit_head x|_=>False end.
Definition bit_result t:=match t with Nil|NetWords.Bit _ Nil=>True|_=>False end.
Definition reply_shape k xs:=match k,xs with
 |split_root _,[x;_]=>low_pair x|choose_digit _ _,[x]=>bit_result x
 |result,[_]|counted _,[_]|expanded _,[_]|normalized _,[_]|compare_candidate _ _ _,[_]=>True
 |copy_candidate _ _,[_;_]|multiply_candidate _ _ _,[_;_]=>True|_,_=>False end.
Definition outer_shape s:=match s with
 |out _=>True|count_bits x _=>bit_head x|expand _ _|down _ _|up _ _=>True
 |compute k (Done xs)=>reply_shape k xs|compute _ _=>False end.
Definition bound w w' u:=w<=w'+12*u /\w'<=w+12*u.
Ltac masses:=cbn [weight term roots job pending post_args duplicate pair_op cell_operation one] in *;unfold bound;lia.
Lemma startup op x u w:(op=half->bit_head x)->
 bound (term u w x) (weight u w (boot op x)) u.
Proof.
 destruct op;intros X;cbn [boot];try masses.
 - specialize(X eq_refl);destruct x;try contradiction;cbn [tail];masses.
 - destruct x;masses.
Qed.
Lemma returned k xs u w:reply_shape k xs->
 bound (weight u w (compute k (Done xs))) (weight u w (ready k xs)) u.
Proof.
 destruct k;destruct xs as [|x [|y [|z zs]]];cbn [reply_shape];try contradiction;intros OK;cbn [ready];try masses.
 - destruct x;try contradiction;[cbn [tail];masses|].
   match type of OK with low_pair (NetWords.Bit _ ?t)=>destruct t end;try contradiction;cbn [tail];masses.
 - destruct x;try contradiction;[cbn [digit negb];masses|].
   match type of OK with bit_result (NetWords.Bit _ ?t)=>destruct t end;try contradiction;cbn [digit negb];masses.
Qed.
Lemma dispatched s u w:outer_shape s->bound(weight u w s)(weight u w(fst(next s)))u.
Proof.
 destruct s as [x|x y|x y|x st|x st|k t];cbn [outer_shape];intros OK.
 - cbn [next fst];masses.
 - destruct x;try contradiction;cbn [next fst];masses.
 - destruct x;cbn [next fst];masses.
 - destruct x;cbn [next fst];masses.
 - destruct st;cbn [next fst];masses.
 - destruct t;try contradiction;apply returned,OK.
Qed.
Corollary wire_use s w:outer_shape s->weight 0 w s=weight 0 w(fst(next s)).
Proof. intro P;pose proof(dispatched s 0 w P);unfold bound in *;lia. Qed.
Corollary cell_change s:outer_shape s->bound(weight 1 (fun _=>0)s)(weight 1 (fun _=>0)(fst(next s)))1.
Proof. apply dispatched. Qed.
