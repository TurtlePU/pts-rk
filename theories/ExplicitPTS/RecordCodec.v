From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes PRAMScan PRAMProgram.
Import ListNotations.

(** One aligned input record occupies four words: opcode, unsigned payload,
    exclusive record end, and zero. Unsupported opcodes and noncanonical
    payloads map to the invalid framing record. End offsets count records. *)
Definition argument t:=match t with rSort k|rVar k|rGlobal k|eSort k|eVar k|eGlobal k|eUse k|step k=>k|_=>0 end.
Definition load_arg t k:=match t with rSort _=>Some (rSort k)|rVar _=>Some (rVar k)|rGlobal _=>Some (rGlobal k)
  |eSort _=>Some (eSort k)|eVar _=>Some (eVar k)|eGlobal _=>Some (eGlobal k)|eUse _=>Some (eUse k)|step _=>Some (step k)
  |_=>if k=?0 then Some t else None end.
Definition unpack op k reserved:=if reserved=?0 then match which catalog op with Some t=>load_arg t k|None=>None end else None.
Definition row (v:bank) i := Cell (unpack (v (4*i)) (v (4*i+1)) (v (4*i+3))) (v (4*i+2)).
Definition records (w:list nat) := map (row (array w)) (seq 0 (length w / 4)).
Definition aligned (w:list nat):=length w mod 4=?0.
Definition pack r:=match code r with Some t=>[opcode t;argument t;limit r;0]|None=>[0;0;limit r;0] end.
Definition encode xs:=flat_map pack xs.
Lemma pack_size r : length (pack r)=4.
Proof. destruct r as [[t|] e];reflexivity. Qed.
Lemma words_count xs : length (encode xs)=4*length xs.
Proof. induction xs;cbn [encode flat_map length];rewrite ?length_app,?pack_size;unfold encode in *;lia. Qed.
Lemma at_slot xs : forall j r,nth_error xs j=Some r -> forall k,k<4 -> nth (4*j+k) (encode xs) 0=nth k (pack r) 0.
Proof.
  induction xs;intros [|j] r H k K;cbn [nth_error] in H;try discriminate;cbn [encode flat_map].
  - injection H as <-;change (nth k (pack a++encode xs) 0=nth k (pack a) 0);rewrite app_nth1 by (rewrite pack_size;lia);reflexivity.
  - rewrite app_nth2 by (rewrite pack_size;lia);rewrite pack_size;replace (4*S j+k-4) with (4*j+k) by lia;now apply IHxs.
Qed.
Lemma row_roundtrip xs i r : nth_error xs i=Some r -> row (array (encode xs)) i=r.
Proof.
  intro H;unfold row,array;replace (4*i) with (4*i+0) at 1 by lia;rewrite !at_slot with (r:=r) by (auto || lia);
    destruct r as [[t|] e];[destruct t|];reflexivity.
Qed.
Theorem record_roundtrip xs : aligned (encode xs)=true /\ records (encode xs)=xs.
Proof.
  unfold aligned,records;rewrite words_count,Nat.mul_comm,Nat.div_mul,Nat.Div0.mod_mul by lia;split;[reflexivity|].
  apply nth_error_ext;intro i;destruct (nth_error xs i) as [r|] eqn:E.
  - assert (K:i<length xs) by (apply nth_error_Some;congruence).
    rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) K);cbn [option_map Nat.add];now rewrite (row_roundtrip _ _ _ E).
  - apply nth_error_None;rewrite length_map,length_seq;now apply nth_error_None.
Qed.
