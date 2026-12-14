From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver RAMParallelFrame RAMFrameLanes RAMAncestors RAMParents
  RAMForestProgram RAMForestDirectory PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine MachineRun BankLayout RankBlocks.
Import ListNotations.

(** The frame decoder, parent/scope tables and declaration directory all
    use the same physical store. The six forest output columns are
    truncated to the record count before later stages index the tables. *)
Definition zero_out n p:=Command n p p p (Publish Lane (ReadAt LeftBank Lane)).
Definition sanitize n ps:=map (zero_out n) ps.
Lemma sanitized n ps m:let cs:=sanitize n ps in Forall legal_stage (history cs m) /\
 (forall p i,run cs m p i=if existsb (Nat.eqb p) ps then absent n (m p) i else m p i) /\
 effort cs<=4*n*length ps /\time cs<=4*length ps.
Proof.
 revert m;induction ps as [|p ps IH];intros m cs;[split;[constructor|split;[reflexivity|cbn;lia]]|].
 set (c:=zero_out n p);set (m0:=transition c m);destruct (all_rows c m (m p) ltac:(intros;reflexivity)) as [L A].
 change (forall i,m0 p i=absent n (m p) i) in A.
 destruct (IH m0) as [J [V [W T]]];split;[constructor;assumption|];split.
 - intros q i;change (run (sanitize n ps) m0 q i=if existsb (Nat.eqb q) (p::ps) then absent n (m q) i else m q i);rewrite V;cbn [existsb];destruct (Nat.eqb_spec q p) as [->|N];cbn [orb].
   + destruct (existsb _ ps);[unfold absent;destruct (i<?n) eqn:E;[rewrite A;unfold absent;rewrite E;reflexivity|reflexivity]|apply A].
   + destruct (existsb _ ps);[unfold absent;destruct (i<?n);[|reflexivity]|];apply untouched;exact N.
 - change (effort (c::sanitize n ps)<=4*n*length (p::ps) /\time (c::sanitize n ps)<=4*length (p::ps));
   cbn [effort time c zero_out width lane_program budget expression_bound Nat.add length];nia.
Qed.
Definition public:=seq 40 6.
Lemma public_mem p:existsb (Nat.eqb p) public=true <->40<=p<46.
Proof. unfold public;rewrite existsb_exists;split;[intros [j [I E]];apply Nat.eqb_eq in E;subst;apply in_seq in I;lia|
 intros K;exists p;split;[apply in_seq;lia|apply Nat.eqb_refl]]. Qed.
Definition preprocess words kind:=let n:=words/4 in FrameDriver.driver words kind ++
  RAMForestProgram.forest n++directory_program n++sanitize n public.
Definition forest_view xs m:=RAMForestProgram.prepared xs m 12.
Definition decoded xs m:=(forall i,m 1 i=tags xs i) /\ (forall i,m 2 i=ends xs i) /\
 (forall i,m 3 i=args xs i).
Lemma to_decoded xs m:forest_view xs m->decoded xs m.
Proof. intros F;split;[exact (F 0 ltac:(lia))|];split;[exact (F 1 ltac:(lia))|exact (F 2 ltac:(lia))]. Qed.
Lemma scan_one n k p:Forall (fun c=>destination c=p) (scan_commands n p k).
Proof. induction k;[constructor|cbn [scan_commands];apply Forall_app;split;[exact IHk|constructor;[reflexivity|constructor]]]. Qed.
Lemma framed_inputs ws m k:(forall i,m 0 i=array ws i)->decoded (records ws) (run (driver (length ws) k) m).
Proof.
 intros M;destruct (columns_run ws m M) as [_ [T [E A]]];set (n:=length ws/4);set (m0:=run (columns n) m) in *.
 unfold driver;fold n;rewrite run_app;fold m0;set (s:=frame n k);cbn [run];set (m1:=transition s m0);rewrite run_app;cbn [run].
 assert (C:forall p,1<=p<=3->forall i,transition (finish (length ws) n) (run (scan_commands n 4 (scan_depth n)) m1) p i=m0 p i).
 { intros p P i;rewrite untouched by (change (p<>5);lia);rewrite other_scans by lia;unfold m1;apply untouched;change (p<>4);lia. }
 split;[intros i;rewrite C by lia;apply T|];split;[intros i;rewrite C by lia;apply E|intros i;rewrite C by lia;apply A].
Qed.
Lemma forest_keeps (xs:list record) m p: (forall k,3<=k<12->~writes (length xs) k p)->forall i,run (forest (length xs)) m p i=m p i.
Proof.
 intros H;apply prefix_retained;apply Forall_forall;intros c I;apply in_flat_map in I as [k [K C]];apply in_seq in K;
 pose proof (proj1 (Forall_forall _ _) (change_of xs k ltac:(lia)) c C);congruence || (intro D;subst;apply (H k ltac:(lia));exact H0).
Qed.
Lemma directory_writes n:Forall (fun c=>46<=destination c<=55) (directory_program n).
Proof.
 unfold directory_program;constructor;[change (46<=55<=55);lia|];apply Forall_app;split.
 - eapply Forall_impl;[|apply scan_one];cbn;intros c E;rewrite E;lia.
 - constructor;[change (46<=46<=55);lia|];apply Forall_forall;intros c C;apply in_map_iff in C as [k [<- I]];apply in_seq in I;rewrite target_port by lia;lia.
Qed.
Lemma dir_keeps n m p:(p<46 \/55<p)->forall i,run (directory_program n) m p i=m p i.
Proof. intros K;apply prefix_retained;eapply Forall_impl;[|apply directory_writes];cbn;lia. Qed.
Lemma forest_after_dir xs m:forest_view xs m ->forest_view xs (run (directory_program (length xs)) m).
Proof.
 intros F t T;apply (observe xs t m);auto;intros p R;apply dir_keeps.
 assert (I:In t (seq 0 12)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst t;shelve|]);contradiction.
 Unshelve. all: cbn [reads] in R;unfold tower in R;lia.
Qed.
Lemma after_sanitize xs m:let n:=length xs in let cs:=sanitize n public in
 forest_view xs m->prefix_ok xs m 55->forest_view xs (run cs m) /\prefix_ok xs (run cs m) 55 /\
 (forall p i,40<=p<46->n<=i->run cs m p i=0) /\(forall i,run cs m 5 i=m 5 i).
Proof.
 intros n cs F D;destruct (sanitized n public m) as [_ [V _]];fold cs in V.
 assert (E:forall p,~40<=p<46->forall i,run cs m p i=m p i).
 { intros p K i;rewrite V;destruct (existsb _ _) eqn:T;[apply public_mem in T;tauto|reflexivity]. }
 assert (I:forall p i,i<n->run cs m p i=m p i).
 { intros p i H;rewrite V;destruct (existsb _ _);[unfold absent;rewrite (proj2 (Nat.ltb_lt _ _) H);reflexivity|reflexivity]. }
 split.
 - intros t T;pose proof (F t T) as U;assert (J:In t (seq 0 12)) by (apply in_seq;lia).
   cbn in J;repeat (destruct J as [J|J];[subst t;shelve|]);contradiction.
   Unshelve. all: cbn [at_bank] in U |- *;try solve [intros j;rewrite E by lia;apply U].
   all: try solve [intros j H;rewrite I by assumption;apply U;assumption].
   intros j H i N;rewrite E by (unfold tower;lia);apply U;assumption.
 - split.
   + destruct D as [T [B [A [G Q]]]];split;[intros i;rewrite E by lia;apply T|];split;[intros i;rewrite E by lia;apply B|].
     split;[intros i;rewrite E by lia;apply A|];split;[rewrite E by lia;exact G|intros t K i;rewrite E by lia;apply Q;lia].
   + split;[intros p i K H;rewrite V,(proj2 (public_mem p) K);unfold absent;now rewrite (proj2 (Nat.ltb_ge _ _) H)|intros;apply E;lia].
Qed.
Definition charge n:=per_record+16*scan_depth n + 9*price n + (350+16*scan_depth n)+24.
Theorem preprocessing_from_words ws m k:(forall i,m 0 i=array ws i)->
 let xs:=records ws in let n:=length xs in let cs:=preprocess (length ws) k in let z:=run cs m in
 z 5 0=Nat.b2n (aligned ws && framed k xs) /\forest_view xs z /\prefix_ok xs z 55 /\
 (forall p i,40<=p<46->n<=i->z p i=0) /\Forall legal_stage (history cs m) /\
 effort cs<=(n+1)*charge n /\time cs<=charge n.
Proof.
 intros Input xs n cs z;assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 set (frame:=driver (length ws) k);set (m0:=run frame m);set (forest_cs:=forest n);set (m1:=run forest_cs m0);
 set (dc:=directory_program n);set (m2:=run dc m1);set (clean:=sanitize n public).
 destruct (frame_from_words ws m k Input) as [Frame [L _]];fold frame m0 xs in Frame,L.
 destruct (framed_inputs ws m k Input) as [T [E A]];fold frame xs m0 in T,E,A.
 destruct (forest_execute xs m0 T E A) as [H [J [W S]]];fold n forest_cs m1 in H,J,W,S.
 destruct (to_decoded _ _ H) as [T' [E' A']];destruct (directory_execute xs m1 T' E' A') as [D [Q [U V]]];fold n dc m2 in D,Q,U,V.
 pose proof (forest_after_dir xs m1 H) as H';fold n dc m2 in H'.
 destruct (after_sanitize xs m2 H' D) as [F [Dir [Z0 Keep]]];fold n clean in F,Dir,Z0,Keep.
 destruct (sanitized n public m2) as [Legal [_ [CW CT]]];fold clean in Legal,CW,CT.
 assert (C:cs=frame++forest_cs++dc++clean) by (unfold cs,preprocess;rewrite N;reflexivity).
 assert (Out:z=run clean m2) by (unfold z;rewrite C,!run_app;reflexivity).
 rewrite Out;split.
 - rewrite Keep;unfold m2,dc;rewrite dir_keeps by lia;unfold m1,forest_cs;
   rewrite (forest_keeps xs m0 5);[exact Frame|].
   intros t K;assert (I:In t (seq 3 9)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst t;shelve|]);contradiction.
   Unshelve. all: cbn [writes];unfold tower,temp;lia.
 - split;[exact F|];split;[exact Dir|];split;[exact Z0|];split.
   + rewrite C,!history_app;fold m0 m1 m2;rewrite !Forall_app;tauto.
   + pose proof (driver_charge (length ws) k) as Fr;rewrite N in Fr;fold frame in Fr.
     pose proof (append_charge frame (forest_cs++dc++clean));pose proof (append_charge forest_cs (dc++clean));pose proof (append_charge dc clean).
     destruct Fr as [FW FT];unfold public in CW,CT;rewrite length_seq in CW,CT;rewrite C;unfold charge;split;nia.
Qed.
