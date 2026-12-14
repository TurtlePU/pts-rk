From Stdlib Require Import List PeanoNat Lia Sorting.Permutation.
From PTSrk.MM0Compiler.Explicit Require Import SymbolicWire.
From PTSrk.MM0Compiler.Explicit Require Wire.
Import ListNotations.

(** Low seven bits give the sort, bit seven the bound flag. A source
    descriptor occupies a single field even when bit 54 of its mask is set. *)
Definition descriptor sort mask (bound:bool) := mask*256+(if bound then 128 else 0)+sort.
Definition fields wanted flags (ops:list (nat*list nat)) :=
  74 :: tl (signature_fields wanted flags ops).
Definition dummy keep ops sort := term_ keep (ops+sort) [].
Theorem dummy_charge w (W:forall n,w n<=16) (Z:w 0=1) (O:w 1=1) keep ops sort :
  effect (dummy keep ops sort)=(0,true) /\ bytes w (pemit (dummy keep ops sort))<=28.
Proof.
  split; [reflexivity|]. destruct keep; [exact (app_size w W Z O (ops+sort) [])|apply Nat.le_0_l].
Qed.
Theorem scoped_budget w (W:forall n,w n<=16) (Z:w 0=1) (O:w 1=1) wanted flags ops rs xs :
  Forall valid_row rs ->
  Permutation xs (map mark (fields wanted flags ops)++flat_map decl rs++flat_map proofs rs) ->
  36+Wire.size w (payload xs)<=132+
    193*(length flags+total (fun o=>1+length (snd o)) ops+total decl_words rs)+226*total proof_words rs.
Proof.
  intros V P. pose proof (certificate_bytes _ W Z O _ _ _ V P).
  change (length (fields wanted flags ops)) with (length (signature_fields wanted flags ops)) in *.
  pose proof (signature_budget wanted flags ops); lia.
Qed.
Definition scoped_statement_bound := longest_statement.
(** The references for closing a shared open operand are precisely its node
    index and the atom actual indices. Their encoding is independent of its body. *)
Theorem closing_references w (W:forall n,w n<=16) (Z:w 0=1) (O:w 1=1) (calls:list (list nat)) :
  bytes w (flat_map (map mark) calls)<=20*total (@length nat) calls.
Proof.
  induction calls; [reflexivity|]. cbn [flat_map total]; rewrite bytes_app.
  pose proof (marks_size w W Z O a); lia.
Qed.
Print Assumptions dummy_charge.
Print Assumptions scoped_budget.
Print Assumptions scoped_statement_bound.
Print Assumptions closing_references.

(** Two independent file generators. Indices below are local expression
    slots, not byte offsets. The nested generator doubles the same open tree
    k times before closing it separately over u and v. *)
Definition dummy_file :=
  let bound:=descriptor 1 1 true in
  let sig:=map mark (fields 2 [6;0] [(0,[1]);(0,[])]) in
  let point:=append_row sig 2 [bound] [[0;0];[1;0]] [] 1 [] in
  let discharge:=append_row point 2 [bound] [[0;0];[1;0];[2]] [1] 2 [] in
  payload (append_row discharge 6 [] [[2];[4];[1;1]] [] 0
    [call 0 [1] [] 2;call 1 [1] [0] 0]).
Definition nested_file k :=
  let x:=descriptor 0 1 true in let z:=descriptor 0 2 true in
  let cx:=descriptor 1 1 false in
  let sig:=map mark (fields 4 [0;6] [(1,[0]);(1,[1;1]);(1,[x;cx]);(cx,[x;1])]) in
  let box:=append_row sig 2 [x;z;cx] [[0;2];[0;0];[3;1;0]] [0] 2 [] in
  let pair:=append_row box 2 [1;1] [[0;0];[0;1];[2;0;1]] [0;1] 2 [] in
  let tag:=append_row pair 2 [x;1] [[0;1];[0;0];[4;1;0]] [0] 2 [] in
  let untag:=append_row tag 2 [x;1] [[0;0];[0;1];[4;0;1]] [2] 1 [] in
  let pass_:=append_row untag 14 [1] [[0;0];[5];[4;1;0]] [0] 0
    [hyp 0;call 2 [1;0] [0] 2;call 3 [1;0] [1] 0] in
  let relay:=append_row pass_ 14 [x;z;cx] [[0;2];[0;0];[3;1;0];[0;1]] [0] 2
    [hyp 0;call 0 [1;3;0] [0] 2] in
  let e:=4+k in let u:=S e in let l:=2+e in let v:=3+e in
  let r:=4+e in let result:=5+e in let excluded:=6+e in
  let ds:=[[0;2];[0;4];[1;0];[2;1;2];[3;0;3]]++
    map (fun i=>[2;4+i;4+i]) (seq 0 k)++
    [[0;0];[3;u;e];[0;1];[3;v;e];[2;l;r];[0;3]] in
  payload (append_row relay 6 [x;z;descriptor 0 4 true;descriptor 0 8 true;descriptor 1 3 false]
    ds [e] result [hyp 0;call 4 [e] [0] e;call 5 [u;excluded;e] [1] l;
         call 5 [v;excluded;e] [1] r;call 1 [l;r] [2;3] result]).
