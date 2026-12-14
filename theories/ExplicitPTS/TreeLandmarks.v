From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes CompactMachine CompactRecords
 RecordRequests TreeEncoding TreeSpine TreeOffsets TreeRelocation TreeCount TreeKeys TreeMove TreeDriver
 RecordCodec FrameDriver RAMForestDriver PRAMScan PRAMProgram PRAMState PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix MachineRun.
Import ListNotations.

(** Public cells 36 and 37 give the final subject and the synthetic
    product roots. They survive reuse of the decoder's scratch banks. *)
Definition save_body:=Command 1 2 2 36 (Publish Lane (ReadAt LeftBank (Const 1))).
Definition save_domains n:=Command n 11 11 37 (Publish Lane (ReadAt LeftBank Lane)).
Definition mark words:=TreeDriver.from_words words++[save_body;save_domains (words/4)].
Lemma saved n m:let c:=save_body in let d:=save_domains n in let s:=run [c;d] m in
 s 36 0=m 2 1 /\(forall i,i<n->s 37 i=m 11 i) /\(forall p,p<>36->p<>37->forall i,s p i=m p i) /\Forall legal_stage (history [c;d] m).
Proof. intros c d s;set (u:=transition c m);destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];
 destruct (command_lane d u ltac:(intros;reflexivity)) as [J D];unfold s;cbn [run history];fold u;split.
 - rewrite untouched by discriminate;exact (A 0 Nat.lt_0_1).
 - split;[intros i I;change (transition d u (destination d) i=m 11 i);rewrite (D i I);apply untouched;discriminate|].
   split;[intros p P Q i;unfold u;rewrite !untouched by assumption;reflexivity|auto using Forall_nil,Forall_cons].
Qed.
Lemma after_move xs m:TreeMove.inputs xs m->let n:=length xs in let z:=run (TreeMove.commands n) m in
 z 2 1=ends xs 1 /\forall j,j<n->z 11 j=TreeRelocation.key xs (depth xs) j.
Proof.
 intros M n z;destruct (kernels_run 64 (word_stages n) m m (valid_stages n) (fun _ _ _=>eq_refl)) as [_ V];fold z in V.
 destruct (header_result xs m (base_tag _ _ M) (base_end _ _ M)) as [_ [K [_ Keep]]];fold n in K,Keep.
 set (head:=semantics (TreeKeys.header n) m);fold head in K,Keep.
 assert (S:forall p, p=2 \/p=11->forall i,semantics (word_stages n) m p i=head p i).
 { intros p P i;destruct P as [->| ->];unfold word_stages,row_program;rewrite !steps_app;
   change (semantics (TreeKeys.header n) m) with head;cbn [moves semantics];unfold emit_field;repeat rewrite at_other by discriminate;reflexivity. }
 split;[rewrite (V 2 ltac:(lia)),S,Keep by (auto || lia);apply base_end,M|intros;rewrite (V 11 ltac:(lia)),S by auto;apply K;auto].
Qed.
Lemma points xs ds e:forall p,placed xs p (proof_node (nest ds e))->forall j,j<=length ds->
 TreeSpine.position xs p j=p+j+domain_size (firstn j ds).
Proof.
 induction ds as [|d ds IH];intros p X [|j] J.
 - change (p=p+0+0);lia.
 - cbn [length] in J;lia.
 - change (p=p+0+0);lia.
 - cbn [length] in J.
 unfold TreeSpine.position;rewrite Nat.iter_succ_r;fold (TreeSpine.position xs (TreeSpine.next_pos xs p) j).
 pose proof (located_child _ _ _ 1 (proof_node (nest ds e)) X eq_refl) as Y.
 change (placed xs (TreeSpine.next_pos xs p) (proof_node (nest ds e))) in Y;rewrite (IH _ Y j ltac:(lia)).
 pose proof (located_child _ _ _ 0 (proof_node d) X eq_refl) as D;change (placed xs (S p) (proof_node d)) in D.
 change (TreeSpine.next_pos xs p) with (ends xs (S p));rewrite (located_end _ _ _ D);cbn [firstn domain_size];lia.
Qed.
Theorem tree_landmarks ws m:(forall i,m 0 i=array ws i)->let xs:=records ws in
 let n:=length xs in let cs:=mark (length ws) in let z:=run cs m in
 z 39 0=Nat.b2n (aligned ws && framed claim xs) /\ z 38 0=depth xs /\
 (forall q,xs=emit 0 (original q) [] ->let ys:=emit 0 (scratch q) [] in let d:=length (forward (declarations q)) in
   (forall i,z 0 i=array (RecordCodec.encode ys) i) /\z 36 0=TreeSpine.position ys 2 d /\
     forall j,j<d->z 37 j=TreeSpine.position ys 2 j) /\
 Forall legal_stage (history cs m) /\work (history cs m)<=(n+1)*(TreeDriver.total n+10) /\span (history cs m)<=TreeDriver.total n+10.
Proof.
 intros M xs n cs z;assert (N:length ws/4=n) by (unfold n,xs,RecordCodec.records;now rewrite length_map,length_seq).
 set (move:=from_words (length ws));set (u:=run move m);destruct (tree_move_program ws m M) as [F [H [Out [L [W T]]]]];fold move xs n u in F,H,Out,L,W,T.
 set (frame:=FrameDriver.driver (length ws) claim);set (s:=run frame m);destruct (framed_inputs ws m claim M) as [Tags [Ends Args]];fold xs frame s in Tags,Ends,Args.
 assert (Inp:TreeMove.inputs xs s) by (intros [] i;unfold TreeMove.port,TreeMove.read;rewrite ?Tags,?Args,?Ends;unfold tags,args,ends;destruct (nth_error xs i) as [[[t|] k]|];reflexivity).
 destruct (after_move xs s Inp) as [B K];assert (U:u=run (TreeMove.commands n) s) by (unfold u,move,from_words;now rewrite run_app,N).
 fold n in B,K;rewrite <-U in B,K.
 destruct (saved n u) as [Subject [Roots [Keep J]]];unfold z,cs,mark;rewrite run_app,history_app,N;fold move u.
 split;[rewrite Keep by lia;exact F|split;[rewrite Keep by lia;exact H|]];split.
 - intros q X;cbn zeta;set (ys:=emit 0 (scratch q) []);set (ds:=forward (declarations q));set (d:=length ds);fold d.
   assert (CX:placed xs 1 (original_context (declarations q))) by (assert (Located:placed xs 0 (original q)) by (exists [];now rewrite X);exact (proj1 (children_placed _ _ _ Located))).
   assert (NY:placed ys 2 (proof_node (nest ds (RAMCode.proof q)))) by (assert (Located:placed ys 0 (scratch q)) by (now exists []);exact (proj1 (proj2 (children_placed _ _ _ Located)))).
   assert (Count:depth xs=d) by (rewrite X;apply context_count).
   split;[intros i;rewrite Keep by lia;apply Out,X|split].
   + rewrite Subject,B,(boundary _ _ CX),(points ys ds (RAMCode.proof q) 2 NY d ltac:(unfold d;lia));reflexivity.
   + intros j G;pose proof (located_size _ _ _ CX) as Room;rewrite context_extent in Room;fold n ds d in Room.
     rewrite Roots,K,Count,(points ys ds (RAMCode.proof q) 2 NY j ltac:(unfold d in G;lia)) by lia;apply (key_position _ _ CX j G).
 - split;[apply Forall_app;split;auto|];rewrite work_app,span_app;
   pose proof (charged [save_body;save_domains n] u) as [A B0];cbn [effort time save_body save_domains width lane_program budget expression_bound] in A,B0;split;nia.
Qed.
