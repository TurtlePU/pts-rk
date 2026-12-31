From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMClosed PRAMClassifyProgram PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMProbeLevels.
Import ListNotations.

(** The subtree at the first literal hole supplies a common candidate.
    Table ports 304 and 307 use the physical token arena's stride. *)
Definition seed q:=
 [atrow q 233 (eq (cell 232) (cell 217));
  atrow q 234 (add (cell 223) (choose (cell 233) (lit 0) (cell 232)));
  atrow q 235 (choose (cell 233) (cell 224) (load 98 (cell 234)))].
Definition candidate_address (s:store) r:=if s 232 r=?s 217 r then s 223 r else s 223 r+s 232 r.
Definition candidate_length s r:=if s 232 r=?s 217 r then s 224 r else s 98 (candidate_address s r).
Lemma seed_takes q s r:r<q->let z:=semantics (seed q) s in
 z 233 r=Nat.b2n (s 232 r=?s 217 r) /\z 234 r=candidate_address s r /\z 235 r=candidate_length s r.
Proof.
 intros R z;set (a:=step (atrow q 233 (eq (cell 232) (cell 217))) s);
 set (b:=step (atrow q 234 (add (cell 223) (choose (cell 233) (lit 0) (cell 232)))) a).
 assert (Flag:a 233 r=Nat.b2n (s 232 r=?s 217 r)) by (unfold a;rewrite at_self by auto;reflexivity).
 assert (Addr:b 234 r=candidate_address s r).
 { unfold b;rewrite at_self by auto;cbn [value add calculate];rewrite choose_value;cbn [value cell lit];
   rewrite Flag;unfold a;rewrite !at_other by lia;unfold candidate_address;destruct (_=?_);cbn;lia. }
 change z with (step (atrow q 235 (choose (cell 233) (cell 224) (load 98 (cell 234)))) b).
 rewrite !at_other,at_self by lia;rewrite Addr;unfold b at 1;rewrite at_other,Flag by lia;rewrite choose_value;
 cbn [value cell];rewrite Addr;unfold b;rewrite !at_other by lia;rewrite Flag;unfold a;rewrite !at_other by lia;
 unfold candidate_length;destruct (_=?_);auto.
Qed.
Definition left_min n:=load 307 (add (mul (cell 236) (lit n)) (cell 234)).
Definition right_min n:=load 307 (add (mul (cell 236) (lit n)) (add (cell 234) (sub (cell 235) (cell 237)))).
Definition scope_result q n:=let d:=load 97 (cell 234) in
 atrow q 238 (choose (cell 217)
   (choose (cell 233) (lit 1) (mul (lit 2) (mul (lt (cell 232) (cell 224)) (mul (lt d (left_min n)) (lt d (right_min n))))))
   (lit 0)).
Definition candidate_tag top levels p b t atp len depth:=
 if b=?0 then 0 else if p=?b then 1 else if (p<?t) && (depth<?range_min top levels atp len) then 2 else 0.
Lemma scope_result_reads q r s top levels n i:
 r<q->s 233 r=Nat.b2n (s 232 r=?s 217 r)->s 234 r=i->
 s 236 r=Nat.log2 (s 235 r)->s 237 r=2^Nat.log2 (s 235 r)->
 (s 217 r<>0 ->s 232 r<>s 217 r->s 232 r<s 224 r->
   forall j,j=i \/ j=i+(s 235 r-2^Nat.log2 (s 235 r))->
   s 307 (Nat.log2 (s 235 r)*n+j)=PRAMClosed.minimum top levels (Nat.log2 (s 235 r)) j)->
 step (scope_result q n) s 238 r=candidate_tag top levels (s 232 r) (s 217 r) (s 224 r) i (s 235 r) (s 97 i).
Proof.
 intros R Flag Pos Log Pow Tab;unfold scope_result;rewrite at_self by auto;rewrite !choose_value;
 cbn [value cell lit mul lt left_min right_min add sub calculate];rewrite Flag,Pos,Log,Pow;unfold candidate_tag.
 destruct (Nat.eqb_spec (s 217 r) 0);[reflexivity|];destruct (Nat.eqb_spec (s 232 r) (s 217 r));cbn [Nat.eqb Nat.b2n];[reflexivity|].
 destruct (Nat.ltb_spec (s 232 r) (s 224 r));cbn [andb Nat.b2n Nat.mul];[|reflexivity].
 rewrite !Tab by auto;unfold range_min;destruct (Nat.ltb_spec (s 97 i) (PRAMClosed.minimum top levels (Nat.log2 (s 235 r)) i)),
 (Nat.ltb_spec (s 97 i) (PRAMClosed.minimum top levels (Nat.log2 (s 235 r)) (i+(s 235 r-2^Nat.log2 (s 235 r)))));
 (match goal with |- context[s 97 i <? Nat.min ?x ?y]=>destruct (Nat.ltb_spec (s 97 i) (Nat.min x y)) end);cbn;lia.
Qed.
