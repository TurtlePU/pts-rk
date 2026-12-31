From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RecordCodec RecordRequests FileBindings
  ParallelJudgments ParallelRanks RankLayout IndexedRanks FileRanks PhysicalHeads RankSegments RankBlocks HeadProgram HeadColumns
  RankPipeline RankCost RankComputed RankWindow RankAssembly PRAMScan PRAMProgram PRAMState MachineRun MachinePorts BankLayout.
Import ListNotations.

Definition copy n p d:=Command n p p d (Publish Lane (ReadAt LeftBank Lane)).
Definition padded n (f:nat->nat) i:=if i<?n then f i else 0.
Lemma copied n p d m:let c:=copy n p d in legal_stage (as_stage c m) /\forall i,transition c m d i=padded n (m p) i.
Proof. intro c;apply store_rows;intros i I;unfold padded;
  [rewrite (proj2 (Nat.ltb_lt i n) I);reflexivity|now rewrite (proj2 (Nat.ltb_ge i n) I)]. Qed.
Definition base p:=200+p.
Definition columns n cap:=preparation n++blocks cap++[copy n 43 200;copy n 2 201].
Definition program n h:=columns n (2^h)++map (rename base) (schedule h).
Definition output:=207.
Definition inputs xs k m:=supplies xs m /\m 46 0=k /\
 (forall p,p<length xs->m 40 p=parents xs p) /\(forall p,p<length xs->m 43 p=owner xs p).
Lemma ready xs k cap m :length xs<=cap->inputs xs k m->
 let cs:=columns (length xs) cap in let s:=run cs m in
 Forall legal_stage (history cs m) /\(forall i,i<cap->s 200 i<cap) /\
 (forall i,i<length xs->s 200 i=owner xs i) /\(forall i,i<length xs->s 201 i=ends xs i) /\
 exists a b,(forall j,j<length xs->a j=single (main xs (rank_before xs (file_indices xs k)) j)) /\
 (forall j,j<length xs->b j=slot xs (rank_before xs (file_indices xs k)) j) /\
 (forall i,i<4*cap->s 202 i=word a i) /\(forall i,i<4*cap->s 203 i=word b i).
Proof.
  intros N [M [Count [Par Group]]] cs s;set (n:=length xs);set (u:=run (preparation n) m);set (v:=run (blocks cap) u).
  destruct (prepared xs k m M Count) as [L [H Keep]];fold n u in H,L,Keep.
  assert (V:supplies xs u) by (intros c i I;rewrite Keep by (destruct c;discriminate);apply M,I).
  assert (P:forall i,i<length xs->u 40 i=parents xs i) by (intros;rewrite Keep by discriminate;auto).
  pose proof (block_matches xs k u V P H) as Both.
  destruct (block_rows cap u) as [J [A [B KeepB]]];fold v in A,B,KeepB.
  set (w:=transition (copy n 43 200) v);destruct (copied n 43 200 v) as [C G];fold w in G.
  destruct (copied n 2 201 w) as [F E].
  unfold s,cs,columns;fold n;rewrite !history_app,!run_app;fold u v;cbn [run history];fold w.
  split;[rewrite !Forall_app;split;[exact L|split;[exact J|constructor;[exact C|constructor;[exact F|constructor]]]]|].
  assert (Gr:forall i, w 200 i=padded n (owner xs) i).
  { intro i;rewrite G;unfold padded;destruct (Nat.ltb_spec0 i n);auto;rewrite KeepB,Keep by discriminate;auto. }
  split;[intros i I;rewrite untouched by discriminate;rewrite Gr;unfold padded;destruct (i<?n);pose proof (owner_le xs i);lia|].
  split;[intros i I;rewrite untouched by discriminate;rewrite Gr;unfold padded;now rewrite (proj2 (Nat.ltb_lt i n) I)|].
  split;[intros i I;rewrite E;unfold padded;rewrite (proj2 (Nat.ltb_lt i n) I);unfold w;rewrite untouched,KeepB,Keep by discriminate;apply (M HeadProgram.stop i I)|].
  exists (start_at u),(event_at u);split;[intros;apply Both;auto|];split;[intros;apply Both;auto|].
  unfold w;split;intros;rewrite !untouched by discriminate;auto.
Qed.
Definition cost h:=head_budget+310+8*rate h.
Lemma static_cost n h:n<=2^h ->effort (program n h)<=2^h*cost h /\time (program n h)<=cost h.
Proof.
  intro N;unfold program,columns;repeat match goal with |-context[effort (?a++?b)]=>destruct (append_charge a b) as [A B];rewrite A,B;clear A B end.
  destruct (rename_cost base (schedule h)) as [A B];rewrite A,B;pose proof (pipeline_charge h);pose proof (block_charge (2^h));pose proof (preparation_size n).
  cbn [effort time copy width lane_program budget expression_bound];unfold cost;nia.
Qed.
Theorem run_ranks xs k h m:length xs<=2^h->inputs xs k m->
 let cs:=program (length xs) h in (forall j,S j<=ends xs j<=length xs->run cs m output j=optional_word (computed xs (file_indices xs k) h j)) /\
 Forall legal_stage (history cs m) /\work (history cs m)<=2^h*cost h /\span (history cs m)<=cost h.
Proof.
  intros N V cs;set (ys:=columns (length xs) (2^h));set (s:=run ys m);set (z:=fun p=>s (base p)).
  destruct (ready xs k (2^h) m N V) as [L [Range [G [E [a [b [A [B [MA MB]]]]]]]]];fold ys s in L,Range,G,E,A,B,MA,MB.
  destruct (padded_rank_program xs (file_indices xs k) h z a b N Range G E A B MA MB) as [Result [J _]].
  destruct (relocated base ltac:(unfold base;intros;lia) (schedule h) z s (fun _ _=>eq_refl)) as [Z Good].
  split;[intros j Q;unfold cs,program;rewrite run_app;change (run (map (rename base) (schedule h)) s (base 7) j=optional_word (computed xs (file_indices xs k) h j));rewrite Z;apply Result,Q|].
  split;[unfold cs,program;rewrite history_app;apply Forall_app;split;[exact L|apply Good,J]|].
  pose proof (charged cs m);pose proof (static_cost _ _ N) as Cost;fold cs in Cost;lia.
Qed.
