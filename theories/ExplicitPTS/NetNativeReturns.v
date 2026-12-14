From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange NetControl NetNativeRules.
Import ListNotations.
Definition skeleton (k:post):=match k with
 |Build frame=>Build frame
 |StartMerge dir=>StartMerge dir
 |MergeChildren dir=>MergeChildren dir
 |InitialValue=>InitialValue
 |AfterPropagation=>AfterPropagation
 |Divide l r=>Divide (Wire 0) (Wire 1)
 |Restore x=>Restore (Wire 0)
 |Rejoin l=>Rejoin (Wire 0)
 |Keep t=>Keep (Wire 0)
 |Ordered=>Ordered
 |BankCopies=>BankCopies
 |Marked orig=>Marked (Wire 0)
 |Propagated orig=>Propagated (Wire 0)
 |SortReplies=>SortReplies
 |StartGather=>StartGather
 |TagChildren request l r=>TagChildren request (Wire 0) (Wire 1)
 |StoreValue value=>StoreValue (Wire 0)
 |StripKeys=>StripKeys
 |MulCopies rest acc=>MulCopies (Wire 0) (Wire 1)
 |MulNext rest shifted=>MulNext (Wire 0) (Wire 1)
 |AddFlag q=>AddFlag q
 |ContinueTest x tail=>ContinueTest x (Wire 0)
 |Canonical=>Canonical
 |StripZeros=>StripZeros
 |BroadcastBoth l r=>BroadcastBoth (Wire 0) (Wire 1)
 |Fetched default=>Fetched (Wire 0)
 |UnwrapBoth l r=>UnwrapBoth (Wire 0) (Wire 1)
 |EnumerateBoth l r=>EnumerateBoth (Wire 0) (Wire 1)
 |AddCounts=>AddCounts
 end.
Definition return_rule k n:=unary_return(skeleton k)(links(length(post_slots k))n).
Definition join_rule k l r:=option_map Done (finish2 k (links 0 l)(links l r)).
Definition unaries:=concat[
 flat_map(fun b=>[Bits b]) bools;
 [Leaves];
 [Siblings];
 flat_map(fun b=>[DigitOut b]) bools;
 [LeafOut]].
Definition posts:=concat[
 flat_map(fun frame=>[Build frame]) unaries;
 flat_map(fun dir=>[StartMerge dir]) bools;
 flat_map(fun dir=>[MergeChildren dir]) bools;
 [InitialValue];
 [AfterPropagation];
 [Divide (Wire 0) (Wire 1)];
 [Restore (Wire 0)];
 [Rejoin (Wire 0)];
 [Keep (Wire 0)];
 [Ordered];
 [BankCopies];
 [Marked (Wire 0)];
 [Propagated (Wire 0)];
 [SortReplies];
 [StartGather];
 flat_map(fun request=>[TagChildren request (Wire 0) (Wire 1)]) bools;
 [StoreValue (Wire 0)];
 [StripKeys];
 [MulCopies (Wire 0) (Wire 1)];
 [MulNext (Wire 0) (Wire 1)];
 flat_map(fun q=>[AddFlag q]) bools;
 flat_map(fun x=>[ContinueTest x (Wire 0)]) bools;
 [Canonical];
 [StripZeros];
 [BroadcastBoth (Wire 0) (Wire 1)];
 [Fetched (Wire 0)];
 [UnwrapBoth (Wire 0) (Wire 1)];
 [EnumerateBoth (Wire 0) (Wire 1)];
 [AddCounts]].
Lemma post_member k:In(skeleton k)posts. Proof. destruct k;try destruct frame;repeat match goal with b:bool|-_=>destruct b end;vm_compute;repeat first [left;reflexivity|right]. Qed.
Lemma shape_slots k:length(post_slots(skeleton k))=length(post_slots k). Proof. now destruct k. Qed.
Lemma shape_again k:skeleton(skeleton k)=skeleton k. Proof. now destruct k. Qed.
Definition returned_fee k n:=tested(length(post_slots k)+n)(return_rule k n).
Lemma return_table:forallb(fun k=>forallb(returned_fee k)[0;1;2])posts=true. Proof. vm_compute;reflexivity. Qed.
Lemma tuple_sizes n:n<=2->In n [0;1;2]. Proof. cbn;lia. Qed.
Theorem return_integrity k n t:n<=2->return_rule k n=Some t->Permutation(flat_map wires(roots t))(seq 0(length(post_slots k)+n)) /\charge t<=12 /\typed t=true.
Proof. intros Len R;pose proof(proj1(forallb_forall _ _)return_table _ (post_member k))as P;pose proof(proj1(forallb_forall _ _)P n(tuple_sizes n Len))as S;unfold returned_fee,return_rule in S;rewrite shape_again,shape_slots in S;unfold return_rule in R;rewrite R in S;now apply sound. Qed.
Definition joins:=[Fork1;Fork2;Cell2;Partners;EmptyPair;Stash;DiscardLeft].
Lemma join_member k:In k joins. Proof. destruct k;vm_compute;tauto. Qed.
Lemma join_table:forallb(fun k=>forallb(fun l=>forallb(fun r=>tested(l+r)(join_rule k l r))[0;1;2])[0;1;2])joins=true. Proof. vm_compute;reflexivity. Qed.
Theorem join_integrity k l r t:l<=2->r<=2->join_rule k l r=Some t->Permutation(flat_map wires(roots t))(seq 0(l+r)) /\charge t<=12 /\typed t=true.
Proof. intros L R J;pose proof(proj1(forallb_forall _ _)join_table k(join_member k))as P;pose proof(proj1(forallb_forall _ _)P l(tuple_sizes l L))as Q;pose proof(proj1(forallb_forall _ _)Q r(tuple_sizes r R))as S;cbn beta in S;rewrite J in S;now apply sound. Qed.
Lemma plugged_region env r:connect(wire_region env r)=instantiate env(connect r).
Proof. induction r;cbn;congruence. Qed.
Lemma local_exact c t h children xs:inspect t=Some(h,children)->length xs=inports c->
 invoke(Local c)t xs=option_map(instantiate(children++xs))(job_rule(Local c)h).
Proof. intros H X;cbn [invoke job_rule];unfold contract_pair;rewrite H,X,Nat.eqb_refl;destruct(local c h);cbn;f_equal;apply plugged_region. Qed.
Ltac split_registers xs:=repeat match goal with H:length ?l = ?n|-_=>first [is_var l;destruct l as [|?x ?l];cbn [length] in H;try discriminate;try injection H as H|clear H] end.
Ltac finite_values:=repeat match goal with b:bool|-_=>destruct b|op:PRAMProgram.arithmetic|-_=>destruct op|m:local_map|-_=>destruct m|d:difference|-_=>destruct d end.
Theorem job_exact c t h children xs:inspect t=Some(h,children)->length xs=registers c->
 invoke c t xs=option_map(instantiate(children++xs))(job_rule c h).
Proof. destruct c;[apply local_exact|..]. all:intros H X;cbn [registers] in X;split_registers xs;destruct t;cbn [inspect] in H;try discriminate;inversion H;subst;clear H;try reflexivity;finite_values;reflexivity. Qed.
Theorem return_exact k xs:length xs<=2->unary_return k xs=option_map(instantiate(post_slots k++xs))(return_rule k(length xs)).
Proof. destruct xs as [|a [|b [|d rest]]];cbn [length];try lia;intros _;destruct k;try destruct frame;try reflexivity;finite_values;reflexivity. Qed.
Theorem join_exact k xs ys:length xs<=2->length ys<=2->option_map Done(finish2 k xs ys)=option_map(instantiate(xs++ys))(join_rule k(length xs)(length ys)).
Proof. destruct xs as [|a [|b [|d rest]]],ys as [|u [|v [|w more]]];cbn [length];try lia;intros _ _;destruct k;reflexivity. Qed.
