From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes CompactViews ParallelJudgments RecordRequests FileBindings
 PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions PRAMColumns PRAMMatrix PRAMControllerBounds
 RequestSlots RequestSources RequestFormat RequestLayout RequestDecode RequestBatch.
Import ListNotations.

Definition axes:=[operation;shape;source1;source2;paired;target1;target2;owner].
Definition slot_fields mode n:=map (axis_form mode n) [action;subject;pair;first;second]++[owner_form mode n].
Definition end_offset:=load 63 (lit 0).
Definition view_fields n:=map (fun a=>source_axis n end_offset a (cell 311)) [RequestSources.kind;RequestSources.left;RequestSources.right].
Definition output_fields n:=map (result n) axes.
Definition cols n first fs:=PRAMColumns.commands 340 (batch n first fs).
Definition program mode n:=let q:=lanes mode n in
 cols q 310 (slot_fields mode n)++cols q 316 (view_fields n)++cols q 320 (output_fields n).
Definition budget mode:=RequestBatch.fee (slot_fields mode 0)+RequestBatch.fee (view_fields 0)+RequestBatch.fee (output_fields 0).
Lemma slot_safe mode n:Forall (safe 310) (slot_fields mode n).
Proof. destruct mode;repeat (apply Forall_cons;[apply valid_safe;reflexivity|]);constructor. Qed.
Lemma view_safe n:Forall (safe 316) (view_fields n).
Proof. repeat (apply Forall_cons;[apply valid_safe;reflexivity|]);constructor. Qed.
Lemma output_safe n:Forall (safe 320) (output_fields n).
Proof. repeat (apply Forall_cons;[apply valid_safe;reflexivity|]);constructor. Qed.
Lemma size_uniform mode n:RequestBatch.fee (slot_fields mode n)+RequestBatch.fee (view_fields n)+RequestBatch.fee (output_fields n)=budget mode.
Proof. destruct mode;reflexivity. Qed.
Lemma ports_agree xs h m s:ports xs h m end_offset->below 100 s m->ports xs h s end_offset.
Proof. intros M K;constructor;destruct M as [[T [E [A C]]] D B O Z];
 [split;[intros;rewrite K by lia;apply T|split;[intros;rewrite K by lia;apply E|split;[intros;rewrite K by lia;apply A|rewrite K by lia;exact C]]]
 |intros;rewrite K by lia;apply D;assumption|intros;rewrite K by lia;apply B;assumption
 |intros;rewrite K by lia;apply O;assumption|intros i p I;change (s 63 0=RAMEraseStorage.position xs p);rewrite K by lia;exact (Z i p I)]. Qed.
Definition slot_id a:=match a with action=>0|subject=>1|pair=>2|first=>3|second=>4 end.
Definition view_id a:=match a with RequestSources.kind=>0|RequestSources.left=>1|RequestSources.right=>2 end.
Definition output_id a:=match a with operation=>0|shape=>1|source1=>2|source2=>3|paired=>4|target1=>5|target2=>6|owner=>7 end.
Local Opaque PRAMState.run.
Theorem publish_requests mode xs h m:ports xs h m end_offset->let n:=length xs in let q:=lanes mode n in
 let cs:=program mode n in let z:=run cs m in
 (forall i,i<q->forall a,z (RequestFormat.port a) i=word xs (file_indices xs h) (site mode n i)
  (row mode xs h (m 38 0) (m 36 0) (m 37) i) a) /\
 (forall p,p<310->forall i,z p i=m p i) /\Forall legal_stage (history cs m) /\effort cs<=q*budget mode /\time cs<=budget mode.
Proof.
 intros Meta n q cs z;set (c:=cols q 310 (slot_fields mode n));set (u:=run c m);
 set (d:=cols q 316 (view_fields n));set (v:=run d u);set (e:=cols q 320 (output_fields n)).
 destruct (publish q 310 310 (slot_fields mode n) 340 m ltac:(lia) ltac:(change (310+6<=340);lia) ltac:(lia) (slot_safe mode n)) as [Sl [Ka [La [Wa Ta]]]];fold c u in Sl,Ka,La,Wa,Ta.
 destruct (publish q 316 316 (view_fields n) 340 u ltac:(lia) ltac:(change (316+3<=340);lia) ltac:(lia) (view_safe n)) as [Vw [Kb [Lb [Wb Tb]]]];fold d v in Vw,Kb,Lb,Wb,Tb.
 destruct (publish q 320 320 (output_fields n) 340 v ltac:(lia) ltac:(change (320+8<=340);lia) ltac:(lia) (output_safe n)) as [Out [Kc [Lc [Wc Tc]]]];fold e in Out,Kc,Lc,Wc,Tc.
 assert (U:below 310 u m) by (intros p P i;apply Ka;lia).
 assert (V:below 316 v u) by (intros p P i;apply Kb;lia).
 assert (Mu:ports xs h u end_offset) by (apply (ports_agree _ _ m);[exact Meta|intros p P;apply U;lia]).
 assert (Mv:ports xs h v end_offset) by (apply (ports_agree _ _ u);[exact Mu|intros p P;apply V;lia]).
 assert (Cs:cs=c++d++e) by reflexivity.
 unfold z;rewrite Cs,!run_app,!history_app;fold u v;split.
 - intros i I a;set (r:=row mode xs h (m 38 0) (m 36 0) (m 37) i).
   assert (Slots:stages_row v i r).
   { intro x;rewrite V by (destruct x;cbn [register];lia).
     replace (register x) with (310+slot_id x) by (destruct x;reflexivity).
     exact (eq_trans (Sl (slot_id x) (axis_form mode n x) ltac:(destruct x;reflexivity) i I) (axis_value mode xs h m x i (decoding _ _ _ _ Meta))). }
   assert (Own:v 315 i=site mode n i) by (rewrite V by lia;exact (eq_trans (Sl 5 _ eq_refl i I) (owner_value mode n m i))).
   assert (Views:views xs h v i).
   { intro x;replace (view_register x) with (316+view_id x) by (destruct x;reflexivity).
     pose proof (Vw (view_id x) (source_axis n end_offset x (cell 311)) ltac:(destruct x;reflexivity) i I) as Published.
     pose proof (source_value xs h u end_offset x i (cell 311) Mu) as Read.
     assert (Ref:PRAMExpressions.value u i (cell 311)=u 311 i) by reflexivity.
     rewrite Ref in Read;rewrite (V 311 ltac:(lia) i);exact (eq_trans Published Read). }
   replace (RequestFormat.port a) with (320+output_id a) by (destruct a;reflexivity).
   etransitivity;[exact (Out (output_id a) (result n a) ltac:(destruct a;reflexivity) i I)|];apply decode_row;auto;apply regular_row.
 - split;[intros;rewrite Kc,V,U by lia;reflexivity|].
   split.
   + rewrite !Forall_app;exact (conj La (conj Lb Lc)).
   + pose proof (append_charge c (d++e)) as [A B].
     pose proof (append_charge d e) as [C D].
     rewrite A,B,C,D.
     rewrite <-size_uniform with (n:=n).
     rewrite !Nat.mul_add_distr_l,<-!Nat.add_assoc.
     split;[apply Nat.add_le_mono;[exact Wa|apply Nat.add_le_mono;assumption]|apply Nat.add_le_mono;[exact Ta|apply Nat.add_le_mono;assumption]].
Qed.
