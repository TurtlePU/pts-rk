From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMCode RecordRequests
  CompactMachine CompactRecords TreeEncoding TreeSpine TreeOffsets PRAMScan GroupedRanges.
Import ListNotations.

Definition key xs d j:=if j<?d then ends xs (S (d-j))-(d-j) else S (length xs).
Definition locate xs d i:=lower (S (scan_depth (length xs))) (key xs d) (S i) 0 (length xs)-1.
Definition lowered k r:=Cell (Framing.code r) (limit r-k).
Definition relocated xs d i :=
  if i=?0 then Some (Cell (Some Framing.entry) (length xs)) else
  if i=?1 then Some (Cell (Some emptyFile) 2) else
  if i<?ends xs 1 then let j:=locate xs d i in
    if i=?key xs d j then Some (Cell (Some ePi) (ends xs (ends xs 1)))
    else let shift:=d-S j in option_map (lowered shift) (nth_error xs (i+shift))
  else nth_error xs i.
Lemma key_position xs d:placed xs 1 (original_context d)->let cs:=forward d in forall j,j<length cs->
 key xs (length cs) j=marker cs j.
Proof.
  intros X cs j J;destruct (nth_error cs j) as [v|] eqn:C;[|apply nth_error_None in C;lia].
  destruct (old_domain xs d 1 j v X C) as [_ B];fold cs in B.
  unfold key;rewrite (proj2 (Nat.ltb_lt _ _) J);replace (length cs-j) with (1+(length cs-S j)) by lia.
  rewrite B;unfold marker;lia.
Qed.
Lemma boundary xs d:placed xs 1 (original_context d)->ends xs 1=marker (forward d) (length (forward d)).
Proof. intro C;rewrite (located_end _ _ _ C),context_extent;unfold marker;rewrite firstn_all;lia. Qed.
Lemma hit xs d j c i:let cs:=forward d in let len:=length cs in placed xs 1 (original_context d)->
 nth_error cs j=Some c ->marker cs j<=i<marker cs (S j)->locate xs len i=j.
Proof.
  intros cs len Context C W;pose proof (located_size _ _ _ Context) as Room;rewrite context_extent in Room;fold cs len in Room.
  pose proof (key_position _ _ Context) as Key;fold cs len in Key;assert (J:j<len) by (apply nth_error_Some;congruence).
  assert (Last:marker cs len<=length xs) by (unfold marker,len;rewrite firstn_all;unfold len in Room;lia).
  assert (M:forall x y,x<=y->y<length xs->key xs len x<=key xs len y).
  { intros x y X Y;destruct (Nat.lt_ge_cases y len) as [L|L].
    - rewrite !Key by lia;apply marker_increasing;lia.
    - unfold key at 2;rewrite (proj2 (Nat.ltb_ge _ _) L);destruct (Nat.lt_ge_cases x len) as [B|B];
      [rewrite Key by auto;pose proof (marker_increasing cs x len ltac:(lia) ltac:(lia));lia|unfold key;now rewrite (proj2 (Nat.ltb_ge _ _) B)]. }
  set (r:=lower (S (scan_depth (length xs))) (key xs len) (S i) 0 (length xs)).
  destruct (GroupedRanges.locate (S (scan_depth (length xs))) (length xs) (key xs len) (S i) M 0 (length xs) ltac:(unfold cut;intuition lia)
    ltac:(rewrite Nat.pow_succ_r';pose proof (covers (length xs));pose proof (Nat.pow_nonzero 2 (scan_depth (length xs)) ltac:(lia));lia)) as [A [B U]];fold r in A,B,U.
  assert (R:j<r) by (destruct (Nat.lt_ge_cases j r);auto;specialize (U j ltac:(lia));rewrite Key in U by auto;lia).
  assert (SBound:r<=S j).
  { destruct (Nat.le_gt_cases r (S j));auto;specialize (B (S j) ltac:(lia));destruct (Nat.lt_ge_cases (S j) len) as [L|L].
    - rewrite Key in B by auto;lia.
    - unfold key in B;rewrite (proj2 (Nat.ltb_ge _ _) L) in B;assert (K:S j=len) by lia;rewrite K in W;lia. }
  change (r-1=j);lia.
Qed.
Lemma down_copy xs ys shift q x i :placed xs (q+shift) x->placed ys q x->i<nodes x->
  option_map (lowered shift) (nth_error xs (q+shift+i))=nth_error ys (q+i).
Proof. intros A B I;rewrite (copied_row _ _ _ _ _ _ A B I);destruct (nth_error ys (q+i)) as [[t e]|];[change (Some (Cell t (e+shift-shift))=Some (Cell t e));now rewrite Nat.add_sub|reflexivity]. Qed.
Lemma ordinary_copy xs ys p x i:placed xs p x->placed ys p x->p<=i<p+nodes x->nth_error xs i=nth_error ys i.
Proof. intros A B I;replace i with (p+(i-p)) by lia;rewrite (row_in _ _ _ _ A),(row_in _ _ _ _ B) by lia;reflexivity. Qed.
Theorem scratch_rows q :
 let xs:=emit 0 (original q) [] in let ys:=emit 0 (scratch q) [] in let cs:=forward (RAMCode.declarations q) in
 forall i,i<length xs->relocated xs (length cs) i=nth_error ys i.
Proof.
 intros xs ys cs i I;set (d:=RAMCode.declarations q);set (e:=RAMCode.proof q);set (t:=target q);fold d in cs.
 assert (X:placed xs 0 (original q)) by (now exists []).
 assert (Y:placed ys 0 (scratch q)) by (now exists []).
 set (b:=ends xs 1);set (z:=ends xs b);set (n:=length xs).
 pose proof (children_placed _ _ _ X) as [CX [EX [TX _]]].
 change (placed xs 1 (original_context d)) in CX.
 assert (BC:b=1+nodes (original_context d)) by (apply located_end,CX).
 change (placed xs (1+nodes (original_context d)) (proof_node e)) in EX;
 change (placed xs (1+nodes (original_context d)+nodes (proof_node e)) (CompactRecords.raw_node t)) in TX.
 rewrite <-BC in EX,TX;change (placed xs b (proof_node e)) in EX;pose proof (located_end _ _ _ EX) as Z;fold z in Z.
 rewrite <-Z in TX;change (placed xs z (CompactRecords.raw_node t)) in TX.
 pose proof (children_placed _ _ _ Y) as [Empty [NY [TY _]]].
 change (placed ys 1 (RAMInput.leaf emptyFile)) in Empty.
 change (placed ys 2 (proof_node (nest cs e))) in NY.
 assert (B:b=marker cs (length cs)) by (apply boundary,CX).
 assert (SizeB:b=2+length cs+domain_size cs) by (rewrite B;unfold marker;now rewrite firstn_all).
 assert (Stop:2+nodes (proof_node (nest cs e))=z) by (rewrite nested_extent;lia).
 change (placed ys (2+nodes (proof_node (nest cs e))) (CompactRecords.raw_node t)) in TY;rewrite Stop in TY.
 pose proof (new_body ys cs e 2 NY) as EY;rewrite <-SizeB in EY.
 assert (N:n=z+nodes (CompactRecords.raw_node t)) by
  (unfold n,xs;rewrite emitted_size;unfold original;cbn [nodes length];fold d e t;lia).
 change (i<n) in I;unfold relocated;fold b z n.
 destruct (Nat.eqb_spec i 0) as [->|NZ].
 - rewrite (located_head _ _ _ Y);change (Some (Cell (Some Framing.entry) n)=Some (Cell (Some Framing.entry) (0+nodes (scratch q))));
   unfold n,xs;rewrite scratch_size,emitted_size;cbn;now rewrite Nat.add_0_r.
 - destruct (Nat.eqb_spec i 1) as [->|NZ1];[now rewrite (located_head _ _ _ Empty)|].
   destruct (Nat.ltb_spec0 i b) as [K|K].
   + destruct (straddles cs i ltac:(rewrite <-B;lia)) as [j [v [C W]]].
     pose proof (hit xs d j v i CX C W) as H;fold cs in H;rewrite H.
     assert (J:j<length cs) by (apply nth_error_Some;congruence).
     pose proof (key_position _ _ CX j J) as Key;fold cs in Key;rewrite Key.
     destruct (new_domain ys cs j v e 2 C NY) as [Op [End DV]];fold (marker cs j) in Op,End,DV.
     destruct (Nat.eqb_spec i (marker cs j)) as [->|Dist].
     * unfold tag_at in Op;unfold ends in End;destruct (nth_error ys (marker cs j)) as [[tag last]|];cbn [Framing.code limit] in *;congruence.
     * destruct (old_domain xs d 1 j v CX C) as [Src SPos];fold cs in Src,SPos.
       set (u:=marker cs j);set (shift:=length cs-S j).
       assert (Source:placed xs (S u+shift) (proof_node v)) by
         (rewrite SPos in Src;replace (S u+shift) with (1+S (length cs)+domain_size (firstn j cs)) by (unfold u,marker,shift;lia);exact Src).
       pose proof (marker_next _ _ _ C) as Step;fold u in Step,W,Dist,DV.
       set (delta:=i-S u);assert (D:i=S u+delta) by (unfold delta;lia).
       replace (i+shift) with (S u+shift+delta) by lia;rewrite D;apply (down_copy _ _ _ _ _ _ Source DV);lia.
   + destruct (Nat.lt_ge_cases i z);[apply (ordinary_copy _ _ _ _ _ EX EY);lia|apply (ordinary_copy _ _ _ _ _ TX TY);lia].
Qed.
