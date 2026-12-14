From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordCodec CompactViews ParallelJudgments RecordRequests FileBindings
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMMatrix RequestSlots.

(** The compact layout assigns four slots to every physical record. The
    open-judgment layout covers exactly the wrapped proof, its declaration
    ranks, and the final check against the original literal target. *)
Definition lanes (tree:bool) n:=if tree then 5*n+1 else 4*n.
Definition ordinary xs h i:=nth_error (at_node xs (file_indices xs h) (i/4)) (i mod 4).
Definition row (tree:bool) xs h depth body (spine:nat->nat) i:=let n:=length xs in
 if tree then if i<?4*n then if (2<=?i/4)&&(i/4<?ends xs 2) then ordinary xs h i else None
  else if i<?5*n then if i-4*n<?depth then Some (sort_test (S (spine (i-4*n)))) else None
       else Some (type_test body inline_field (single (raw_at (ends xs 2))))
 else ordinary xs h i.
Definition record_id:=half (half index).
Definition component:=sub index (mul (lit 4) record_id).
Definition ordinary_axis a:=row_axis a record_id component.
Definition ordinary_owner i:=i/4.
Definition site (tree:bool) n i:=if tree && negb (i<?4*n) then 0 else ordinary_owner i.
Definition owner_form (tree:bool) n:=if tree then choose (lt index (lit (4*n))) record_id (lit 0) else record_id.
Definition axis_form tree n a:=let limit:=lit (4*n) in let j:=sub index limit in let zero:=field lit a idle in
 let ordinary:=ordinary_axis a in if tree:bool then
 choose (lt index limit)
  (choose (mul (le (lit 2) record_id) (lt record_id (load 2 (lit 2)))) ordinary zero)
  (choose (lt index (lit (5*n))) (choose (lt j (load 38 (lit 0))) (field lit a (sort (add (load 37 j) (lit 1)))) zero)
   (field lit a (inline (load 36 (lit 0)) false (load 2 (lit 2)) (lit 0)))) else ordinary.
Lemma record_value s i:value s i record_id=i/4.
Proof. change (i/2/2=i/4);rewrite Nat.Div0.div_div;reflexivity. Qed.
Lemma component_value s i:value s i component=i mod 4.
Proof. change (i-4*value s i record_id=i mod 4);rewrite record_value;pose proof (Nat.div_mod i 4 ltac:(lia));lia. Qed.
Lemma ordinary_value xs h s a i:RequestSlots.inputs xs h s->value s i (ordinary_axis a)=field (fun n=>n) a (describe (ordinary xs h i)).
Proof. intros M;unfold ordinary_axis;rewrite row_axis_value with (xs:=xs) (h:=h) by (exact M || (rewrite component_value;apply Nat.mod_upper_bound;lia));now rewrite record_value,component_value. Qed.
Lemma owner_value tree n s i:value s i (owner_form tree n)=site tree n i.
Proof. destruct tree;unfold owner_form,site,ordinary_owner;[rewrite choose_value;cbn [lit lt PRAMExpressions.value calculate];destruct (i<?4*n);cbn [Nat.b2n Nat.eqb negb andb];auto using record_value|apply record_value]. Qed.
Theorem axis_value tree xs h s a i:RequestSlots.inputs xs h s->
 value s i (axis_form tree (length xs) a)=field (fun n=>n) a (describe (row tree xs h (s 38 0) (s 36 0) (s 37) i)).
Proof.
 intro M;pose proof (ordinary_value xs h s a i M) as O;destruct tree;[|exact O].
 unfold axis_form,row;rewrite !choose_value,O;cbn [lt le mul eq sub lit value calculate];rewrite !record_value.
 destruct M as [_ [E _]];rewrite E;destruct (i<?4*length xs);
 [destruct (Nat.ltb_spec (i/4) 2), (Nat.leb_spec 2 (i/4)), (i/4<?ends xs 2);try lia;destruct a;reflexivity|].
 destruct (i<?5*length xs),(i-4*length xs<?s 38 0);destruct a;cbn [describe field address value lit add calculate Nat.eqb Nat.b2n];rewrite ?Nat.add_1_r,?E;reflexivity.
Qed.
