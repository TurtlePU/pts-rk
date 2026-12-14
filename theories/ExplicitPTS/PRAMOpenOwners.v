From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals Streaming PRAMNames PRAMInline PRAMInlineProgram PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRagged PRAMPacking RangeMachine GroupedRanges PRAMExpand.
Import ListNotations.

(** Open-substitution rows allocate exactly their target lengths. A body
    slot beyond the real body's end has zero extent. Querying the global
    array of piece ends finds the source token, even in the middle of
    a shifted argument. Total expanded size never controls lane count. *)
Definition open_width:=mul (lt (cell 221) (load 233 (cell 220))) width_form.
Definition widths (s:store) i:=if s 221 i<?s 233 (s 220 i) then expand_width s i else 0.
Definition owner_keys:=add (start 239 (start 218 (cell 220))) (add (cell 221) (lit 1)).
Definition owner_steps cap:=
 [atrow cap 239 open_width;summed cap 239;atrow cap 241 owner_keys;searched cap cap 241 239 242;
  atrow cap 243 (sub (cell 221) (displacement 239 (cell 220) (cell 242)))].
Definition chunk (s:store) a k:=prefix (fun j=>widths s (a+j)) k.
Lemma chunk_end cap s a k:a+k<=cap->before (scanned cap (widths s)) (a+k)-before (scanned cap (widths s)) a=chunk s a k.
Proof. apply relative_prefix. Qed.
Lemma sum_cut cap f i:i<=cap->prefix (padded cap f) i=prefix f i.
Proof. intro I;apply prefix_agrees;intros j J;unfold padded;now rewrite (proj2 (Nat.ltb_lt j cap) ltac:(lia)). Qed.
Lemma full_sum cap f i:i<=cap->before (scanned cap f) i=prefix f i.
Proof. intro I;destruct i;[reflexivity|cbn [before];unfold scanned,padded;rewrite (proj2 (Nat.ltb_lt i cap) ltac:(lia));apply prefix_agrees;intros j J;now rewrite (proj2 (Nat.ltb_lt j cap) ltac:(lia))]. Qed.
Lemma width_value s i:value s i open_width=widths s i.
Proof. unfold open_width,widths,width_form;cbn [mul lt cell value calculate];rewrite choose_value;cbn [lit cell value];unfold expand_width;
 destruct (_<?_),(_=?_);cbn;lia. Qed.
Lemma open_owner_state cap s:let z:=semantics (owner_steps cap) s in
 (forall i,z 239 i=scanned cap (widths s) i) /\
 (forall row j k a,a=before (s 218) row->s 220 (a+j)=row->s 221 (a+j)=j->a+j<cap->a+k<cap->
   chunk s a k<=j<chunk s a (S k)->z 242 (a+j)=a+k /\z 243 (a+j)=j-chunk s a k) /\
 forall p,p<239 \/243<p->forall i,z p i=s p i.
Proof.
 intro z;set (p:=step (atrow cap 239 open_width) s);set (u:=step (summed cap 239) p);
 set (c:=step (atrow cap 241 owner_keys) u);set (d:=step (searched cap cap 241 239 242) c).
 assert (W:forall i,p 239 i=padded cap (widths s) i).
 { intros i;unfold p;destruct (Nat.ltb_spec i cap) as [I|I];[rewrite at_self,width_value by auto;unfold padded;now rewrite (proj2 (Nat.ltb_lt _ _) I)|].
   cbv beta iota zeta delta [step atrow update assign count port formula];rewrite Nat.eqb_refl;unfold padded;now rewrite (proj2 (Nat.ltb_ge _ _) I). }
 assert (U:forall i,u 239 i=scanned cap (widths s) i).
 { intros i;change (padded cap (fun j=>prefix (p 239) (S j)) i=scanned cap (widths s) i);unfold scanned,padded;destruct (_<?_);auto;apply prefix_agrees;auto. }
 assert (Old:forall port,port<>239->forall i,u port i=s port i).
 { intros port P i;unfold u;cbv beta iota zeta delta [step assign];rewrite (proj2 (Nat.eqb_neq 239 port) ltac:(lia));unfold p;now rewrite at_other by lia. }
 assert (C:forall i,c 239 i=scanned cap (widths s) i) by (intro i;unfold c;rewrite at_other by lia;apply U).
 assert (D:forall port,port<>241->port<>242->forall i,d port i=u port i).
 { intros port A B i;unfold d;cbv beta iota zeta delta [step assign];rewrite (proj2 (Nat.eqb_neq 242 port) ltac:(lia));unfold c;now rewrite at_other by lia. }
 assert (Z:z=step (atrow cap 243 (sub (cell 221) (displacement 239 (cell 220) (cell 242)))) d) by reflexivity.
 rewrite Z;split;[intros;rewrite at_other,D by lia;apply U|];split;[|intros;rewrite at_other,D,Old by lia;reflexivity].
 intros row j k a Start O F J K Chunk;set (key:=prefix (widths s) a+j).
 assert (Ask:c 241 (a+j)=S key).
 { unfold c;rewrite at_self by exact J;unfold owner_keys;cbn [value add calculate cell lit];rewrite !start_value;cbn [value cell].
   rewrite !Old,O,F by lia;rewrite (before_equal (u 218) (s 218) row) by (intros;apply Old;lia);rewrite <-Start.
   rewrite (before_equal (u 239) (scanned cap (widths s)) a) by auto;rewrite full_sum by lia;unfold key;lia. }
 assert (Hit:d 242 (a+j)=a+k).
 { change (padded cap (fun i=>lower (S (scan_depth cap)) (c 239) (c 241 i) 0 cap) (a+j)=a+k);
   unfold padded;rewrite (proj2 (Nat.ltb_lt _ _) J),Ask.
   replace (lower (S (scan_depth cap)) (c 239) (S key) 0 cap) with (ticket cap (S key) (widths s) key).
   - apply (proj2 (proj1 (proj2 (owner_spec cap (S key) (widths s) key ltac:(lia))) (a+k) K));
     unfold key,chunk in *;replace (S (a+k)) with (a+S k) by lia;rewrite !prefix_block;lia.
   - unfold ticket;apply lower_agrees with (n:=cap);intros;try lia;rewrite C;unfold scanned,padded;
     rewrite (proj2 (Nat.ltb_lt _ _) H);symmetry;apply prefix_agrees;intros b B;now rewrite (proj2 (Nat.ltb_lt b cap) ltac:(lia)). }
 rewrite at_other,at_self by lia;rewrite Hit;split;auto;unfold displacement;cbn [sub value cell calculate];rewrite !start_value;cbn [value cell];
 rewrite Hit,!D,!Old,O,F by lia;rewrite (before_equal (d 218) (s 218) row) by (intros;rewrite D,Old by lia;reflexivity);
 rewrite <-Start;rewrite (before_equal (d 239) (scanned cap (widths s)) (a+k)) by (intros;rewrite D by lia;apply U);
 rewrite (before_equal (d 239) (scanned cap (widths s)) a) by (intros;rewrite D by lia;apply U);rewrite chunk_end by lia;reflexivity.
Qed.
