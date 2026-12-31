From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector CompactMachine CompactScope CompactRecords RecordRequests RAMPlacement.
From PTSrk.ExplicitPTS.research Require Import RadixPoolSites.
From PTSrk.ExplicitPTS.research Require RadixPoolPlacement RadixPositionTable RadixArgumentLayout RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Module S:=RadixPoolPlacement. Module R:=RadixPositionTable. Module T:=RadixRAMTrie. Module L:=RadixArgumentLayout.
Fixpoint assigned i (xs:list site):list(nat*nat):=match xs with []=>[]|(_,p)::tl=>(p,i)::assigned(S i)tl end.
Definition list_for lib:=rev(assigned 0(file_at lib 0)).
Definition store_for w lib:=R.raw_fill w(list_for lib)T.Empty.
Lemma assigned_keys i xs:map (@fst _ _)(assigned i xs)=S.keys xs.
Proof. revert i;induction xs as[|[b p]xs IH];intro i;[reflexivity|cbn[map assigned fst];now rewrite IH]. Qed.
Lemma assigned_length i xs:length(assigned i xs)=length xs.
Proof. revert i;induction xs as[|[b p]xs IH];intro i;cbn [assigned length];auto. Qed.
Lemma assigned_slot xs:forall i j b p,nth_error xs j=Some(b,p)->In(p,i+j)(assigned i xs).
Proof. induction xs as[|[e k]xs IH];intros i[|j]b p At;try discriminate;cbn [assigned].
 - injection At as -> ->;left;now rewrite Nat.add_0_r.
 - right;replace(i+S j)with(S i+j)by lia;eapply IH,At.
Qed.
Lemma numeric_keys lib w:L.lib_size lib<=2^w->NoDup(map(R.raw_key w)(list_for lib)).
Proof. intro Fit;unfold list_for,R.raw_key;rewrite map_rev;apply NoDup_rev;rewrite <-(map_map (@fst nat nat)(digits w)),assigned_keys.
 destruct(S.file_ok lib 0)as[N Bounds];apply NoDup_map_NoDup_ForallPairs;auto;intros i j X Y E;specialize(Bounds i X)as I;specialize(Bounds j Y)as J;
 apply(f_equal number)in E;rewrite !digits_number in E by lia;exact E.
Qed.
Lemma count lib:length(file_at lib 0)<=L.lib_size lib.
Proof. destruct(S.file_ok lib 0)as[N Bounds];assert(InSeq:incl(S.keys(file_at lib 0))(seq 0(L.lib_size lib)))by(intros p In0;apply in_seq;apply Bounds,In0).
 pose proof(NoDup_incl_length N InSeq)as E;unfold S.keys in E;rewrite length_map,length_seq in E;exact E. Qed.
Theorem lookup lib w p marked id:L.lib_size lib<=2^w->nth_error(file_at lib 0)id=Some(marked,p)->
 T.read(digits w p)(store_for w lib)=Some(R.tag false,digits(S(S w))id,digits(S(S w))id).
Proof. intros Cap At;pose proof(@assigned_slot _ 0 id marked p At)as Member.
 assert(M:In(p,id)(list_for lib))by(unfold list_for;rewrite <-in_rev;exact Member).
 pose proof(@R.raw_lookup _ w(p,id)(@numeric_keys lib w Cap)M)as Found;unfold R.raw_key,R.raw_value,R.raw_pos in Found;cbn[fst snd]in Found;
 assert(Len:id<length(file_at lib 0))by(apply nth_error_Some;congruence);pose proof(count lib);
 rewrite R.numeric_pad in Found by lia;exact Found. Qed.
Lemma meaning xs lib i marked addr:placed xs 0(library_node lib)->nth_error(file_at lib 0)i=Some(marked,addr)->
 exists t,placed xs addr(raw_node t)/\nth_error(RadixOperands.file_operands lib)i=Some(if marked then AdaptiveMarker.mark 0 t else AdaptiveMarker.embed t).
Proof. intros Pl At;pose proof(@S.file_sites xs lib 0 Pl)as All.
 assert(E:exists a,nth_error(RadixOperandForest.file lib)i=Some a /\S.located xs(marked,addr)a).
 { revert i At;induction All as[|s a ss aa Rel Tail IH];intros[|i]At;try discriminate;[injection At as ->;exists a;auto|apply IH,At]. }
 destruct E as[[b t][Idx [Mark Val]]];cbn[fst snd]in *;subst b;exists t;split;auto.
 rewrite <-RadixOperandForest.file_correct,nth_error_map,Idx;reflexivity.
Qed.
Print Assumptions lookup.
