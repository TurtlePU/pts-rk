From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixPorts RadixLookup RadixPaddedGather
 RadixReplyMachine RadixReplyValues RadixReplyRows RadixGatherPorts.
Import ListNotations.
Set Implicit Arguments.

Definition address_bits w (x:bytes):=fill w (firstn w(tl x)).
Definition comparison (exact:bool) w fw x:=
 if exact then address_bits w x else skipn fw(address_bits w x).
Definition compare_width (exact:bool) w fw:=if exact then w else w-fw.
Lemma address_width w x:length(address_bits w x)=w.
Proof. unfold address_bits;apply fill_length;rewrite length_firstn;lia. Qed.
Lemma compare_size e w fw x:length(comparison e w fw x)=compare_width e w fw.
Proof. destruct e;[apply address_width|unfold comparison;rewrite length_skipn,address_width;reflexivity]. Qed.
Lemma number_bits w x:number(address_bits w x)=address w x.
Proof. unfold address_bits,fill,address;rewrite number_app,zero_tail;lia. Qed.
Lemma number_drop n :forall bs,number(skipn n bs)=number bs/2^n.
Proof.
 induction n as [|n IH];intro bs;[change (number bs=number bs/1);now rewrite Nat.div_1_r|].
 change (skipn (S n) bs) with (skipn n(tl bs)) || replace (skipn(S n)bs) with (skipn n(tl bs)) by (destruct bs;cbn;now rewrite ?skipn_nil).
 rewrite IH,half_value,Nat.div_div by (try apply Nat.pow_nonzero;lia).
 now rewrite Nat.pow_succ_r' by lia.
Qed.
Lemma identical xs ys : same_bits xs ys=true <-> xs=ys.
Proof. revert ys;induction xs as [|[|] xs IH];intros [|[|] ys];cbn;try (split;congruence).
 all: rewrite IH;split;congruence. Qed.
Lemma comparison_eq e w fw q x:
 same_bits(comparison e w fw q)(comparison e w fw x)=
 if e then address w q=?address w x else group_of fw w q=?group_of fw w x.
Proof.
 apply Bool.eq_true_iff_eq;rewrite identical.
 assert (Len:length(comparison e w fw q)=length(comparison e w fw x))by now rewrite !compare_size.
 split.
 - intro E;apply(f_equal number)in E;destruct e;apply Nat.eqb_eq;unfold comparison in E;
   rewrite ?number_drop,!number_bits in E;exact E.
 - intro E;apply binary_injective;[exact Len|].
   destruct e;apply Nat.eqb_eq in E;unfold comparison;rewrite ?number_drop,!number_bits;exact E.
Qed.
Definition render vw val (src:option bytes):=match src with
 |Some x=>true::val x|None=>false::repeat false vw end.
Lemma dispatch_response exact w fw vw val xs q:
 response w vw(comparison exact w fw)val xs q=render vw val(reference exact w fw xs q).
Proof. unfold response,read_payload,reference,check_source;destruct(predecessor _ _ _)as [x|];[|reflexivity].
 rewrite comparison_eq;destruct(if exact then _ else _);reflexivity. Qed.
Theorem exact_answers w vw val xs q:
 response w vw(comparison true w 0)val xs q=render vw val(last_item(filter(fun x=>code w x=?2*address w q)xs)).
Proof. rewrite dispatch_response,exact_read;reflexivity. Qed.
Theorem group_answers w fw vw val xs q:
 let result:=response w vw(comparison false w fw)val xs q in
 (hd false result=false <-> forall x,In x xs -> ~group_candidate w fw q x) /\
 (hd false result=true -> exists x,result=true::val x /\ In x xs /\ group_candidate w fw q x /\
   forall y,In y xs -> group_candidate w fw q y ->address w y<=address w x).
Proof. cbn zeta;rewrite dispatch_response.
 destruct(group_predecessor_total w fw xs q)as [N Y];destruct(reference false w fw xs q)as [x|];
 [split;[cbn;rewrite <-N;split;discriminate|intro _P;exists x;split;[reflexivity|apply Y,eq_refl]]|
 split;[cbn;rewrite <-N;tauto|discriminate]].
Qed.
Print Assumptions exact_answers.
Print Assumptions group_answers.
