From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit PRAMProgram PRAMSourceTape PRAMPatternRules PRAMCodePattern.
Import ListNotations.

(** Syntax readback witnesses uniqueness of the interpretation of a physical
    code tree. It is used in the determinism proof, outside the evaluator. *)
Fixpoint bit_string t:=match t with NetWords.Bit b rest=>b::bit_string rest|_=>[]end.
Lemma string_stream w:bit_string(stream w)=w. Proof. induction w;cbn;congruence. Qed.
Fixpoint tag t:=match t with NetWords.Bit false rest=>S(tag rest)|_=>0 end.
Lemma port_index n:tag(port_node n)=n. Proof. induction n;cbn;congruence. Qed.
Definition gate_at n fields:=let bs:=match fields with Cell w Nil=>bit_string w|_=>[]end in
 match n with
 |0=>Identity|1=>Copy|2=>Drop|3=>Left|4=>Right|5=>BroadcastWord bs|6=>Literal bs
 |7=>MapOp Normalize|8=>MapOp Halve|9=>MapOp SelectValue|10=>MapOp BlankZero
 |11=>MapOp(Arithmetic Plus)|12=>MapOp(Arithmetic Minus)|13=>MapOp(Arithmetic Times)
 |14=>MapOp(Arithmetic Smaller)|15=>MapOp(Arithmetic Same)|16=>MapOp(Arithmetic PRAMProgram.Bit)
 |17=>PairLanes|18=>Fetch|19=>Write|20=>LaneNumbers|21=>CombineBanks|22=>ExposeBank|23=>CountInput|_=>FirstInput end.
Fixpoint read_code x:=match x with Cell l r=>Seq(read_code l)(read_code r)|Fork l r=>Par(read_code l)(read_code r)
 |Leaf(Cell k fields)=>Op(gate_at(tag k)fields)|_=>Op Identity end.
Lemma read_gate g:read_code(encode(Op g))=Op g.
Proof.
 change(Op(gate_at(tag(port_node(gate_id g)))(chain(match g with BroadcastWord bs|Literal bs=>[stream bs]|_=>[]end)))=Op g);rewrite port_index;
 destruct g;try reflexivity;cbn [gate_at gate_id chain];try solve[now rewrite string_stream].
 destruct f;try reflexivity;destruct op;reflexivity.
Qed.
Theorem readback p:read_code(encode p)=p. Proof. induction p;[apply read_gate|cbn;congruence|cbn;congruence]. Qed.
Theorem unique p q:encode p=encode q -> p=q. Proof. intro E;rewrite <-(readback p),<-(readback q),E;reflexivity. Qed.
