From Stdlib Require Import List PeanoNat Lia.
From PTSrk.MM0Compiler.Explicit Require PhysicalRelease ConversionWire SymbolicWire Mixed StockPlan StockRecords WordPlan ReleaseMeaning Release ReplayWork.
From PTSrk.ExplicitPTS Require WordBounds CompactMachine.
Import ListNotations.
Inductive declaration := sort | primitive (params:nat) | definition (u:ReplayWork.schema) | law (u:ReplayWork.schema).
Definition describes d r := match d,Release.raw r with
 | sort,ConversionWire.sort_row _=>True
 | primitive n,ConversionWire.op_row 5 ps _ None=>n=length ps
 | definition u,ConversionWire.op_row _ ps _ (Some code)
 | law u,ConversionWire.assertion _ ps code _=>
      ReplayWork.descriptors u=length ps /\ length (ReplayWork.code u)=length code
 | _,_=>False end.
Fixpoint laws ds:=match ds with []=>[] | law u::xs=>u::laws xs | _::xs=>laws xs end.
Fixpoint defs ds:=match ds with []=>[] | definition u::xs=>u::defs xs | _::xs=>defs xs end.
Definition reference d:=match d with law u | definition u=>ReplayWork.width u | _=>1 end.
Definition largest ds:=fold_right (fun d m=>Nat.max (reference d) m) 1 ds.
Lemma largest_cons d ds : largest (d::ds)=Nat.max (reference d) (largest ds).
Proof. reflexivity. Qed.
Lemma width_cons u us : ReplayWork.max_width (u::us)=Nat.max (ReplayWork.width u) (ReplayWork.max_width us).
Proof. reflexivity. Qed.
Definition input_width r:=match Release.raw r with
 | ConversionWire.assertion _ ps us _ | ConversionWire.op_row _ ps _ (Some us)=>1+length ps+length us
 | _=>1 end.
Lemma input_max ds rs : Forall2 describes ds rs->largest ds=fold_right (fun r m=>Nat.max (input_width r) m) 1 rs.
Proof. induction 1;[reflexivity|]. rewrite largest_cons;cbn [fold_right];rewrite IHForall2;f_equal.
  unfold describes in H;unfold input_width;destruct x,(Release.raw y) as [|k ps z [tape|]|k ps us body];
    cbn [reference];try contradiction;try reflexivity;try (destruct k as [|[|[|[|[|[|k]]]]]];contradiction || reflexivity).
  all: unfold ReplayWork.width;destruct H;congruence.
Qed.
Lemma maxes ds : ReplayWork.max_width (laws ds)<=largest ds /\ ReplayWork.max_width (defs ds)<=largest ds.
Proof. induction ds as [|[|p|u|u] ds IH]; [split;reflexivity| | | |];rewrite largest_cons;
  cbn [laws defs reference]; rewrite ?width_cons;split;lia. Qed.
Lemma positive ds : 1<=largest ds.
Proof. pose proof (maxes ds);pose proof (ReplayWork.positive (laws ds));lia. Qed.

(** Primitive signatures are public MM0 text, including every formal.
    Local operations are definitions. Loading rows includes frame/mask scans,
    declaration unification and comparison of the independent public image.
    A directory node and each of its child slots are visited once per pass. *)
Definition load d:=match d with sort=>1 | primitive n=>1+n
  | definition u | law u=>1+ReplayWork.descriptors u+length (ReplayWork.code u)+ReplayWork.slots (ReplayWork.dag u) end.
Definition public_formals d:=match d with primitive n=>n | _=>0 end.
Lemma load_one d : load d<=2*reference d+public_formals d.
Proof. destruct d;cbn [load reference public_formals];try lia;
  pose proof (ReplayWork.positions_weight _ _ (ReplayWork.locations u)) as P;rewrite ReplayWork.slot_count in P;
  pose proof (ReplayWork.children_paid _ _ (ReplayWork.parsed u));unfold ReplayWork.width;lia. Qed.
Lemma load_cost ds : SymbolicWire.total load ds<=2*length ds*largest ds+SymbolicWire.total public_formals ds.
Proof. induction ds;[cbn;lia|]. cbn [SymbolicWire.total length];change (largest (a::ds)) with (Nat.max (reference a) (largest ds)).
  pose proof (load_one a);pose proof (Nat.le_max_l (reference a) (largest ds));pose proof (Nat.le_max_r (reference a) (largest ds)).
  destruct (Nat.max_dec (reference a) (largest ds)) as [E|E];rewrite E in *;nia. Qed.

(** Every proof-bearing declaration uses the exact mixed trace in its row.
    Pointer-key lookups and updates count as word-RAM operations. *)
Section Run.
Variable ds:list declaration.
Definition proof_cost r v := match Release.meaning r with Release.prove _ c p=>
  ReplayWork.replay (laws ds) (defs ds) (Release.ops p) (ReleaseMeaning.hypotheses c) eq
   ([],map Mixed.expr (Release.initial p),0) (Release.commands p)
   ([Mixed.proof (Release.result p) (Release.proof p)],Release.heap p,length (ReleaseMeaning.hypotheses c)) v
 | _=>v=0 end.
Lemma body_cost r v : Release.shape r -> proof_cost r v -> v<=ConversionWire.P (Release.raw r)*(3+3*largest ds).
Proof.
  unfold proof_cost,Release.shape;destruct (Release.meaning r) as [|n c|name c p];intros S H;try (subst;lia).
  pose proof (ReplayWork.replay_bound _ _ _ _ _ _ _ _ _ _ _ _ H) as V.
  destruct (Release.raw r) as [| |k ps us [[xs g]|]];try contradiction;destruct S as [_ E].
  apply (f_equal (@length nat)) in E;rewrite !length_map in E.
  change (v<=length xs*(3+3*largest ds));rewrite <-E in V;unfold ReplayWork.replay_width in V.
  eapply Nat.le_trans;[exact V|apply Nat.mul_le_mono_l;pose proof (maxes ds);lia].
Qed.
Lemma bodies_cost rs ws : Forall Release.shape rs -> Forall2 proof_cost rs ws ->
  fold_right Nat.add 0 ws<=Release.P rs*(3+3*largest ds).
Proof. intros S T;induction T;[cbn;lia|]. inversion S;subst. cbn [fold_right];unfold Release.P in *;
  cbn [map SymbolicWire.total];pose proof (body_cost x y H2 H);specialize (IHT H3);nia. Qed.
End Run.
Definition addresses ds r := match Release.meaning r with
 | Release.prove _ _ p=>Forall (fun op=>ReplayWork.reads_present (laws ds) (defs ds) (fst op)) (Release.commands p)
 | _=>True end.
Lemma metering_total ds site spec rs st : Release.history site spec eq rs st ->
  Forall (addresses ds) rs -> exists ws,Forall2 (proof_cost ds) rs ws.
Proof.
  induction 1;intro refs;[exists [];constructor|].
  apply Forall_app in refs as [prev endref];inversion endref as [|? ? ref _];subst.
  destruct (IHhistory prev) as [ws W]. assert (exists v,proof_cost ds r v).
  { unfold addresses in ref;unfold proof_cost;destruct H1;try (exists 0;reflexivity).
    all:destruct H1 as [_ [trace _]];eapply ReplayWork.measured_trace;eassumption. }
  destruct H2 as [v V];exists (ws++[v]);apply Forall2_app;auto.
Qed.
Lemma shapes site spec rs st : Release.history site spec eq rs st -> Forall Release.shape rs.
Proof. induction 1;[constructor|apply Forall_app;split;auto]. Qed.

(** A complete traversal on each side of the transfer: physical image,
    row directories, semantic replay and output slots. Traversing the stock
    record machine is bounded separately in Release.emitted_bounds. *)
Definition pass ds (rs:list Release.row) ws (table:list nat) jobs := length table+length rs+SymbolicWire.total load ds+
  fold_right Nat.add 0 ws+jobs.
Theorem full_replay k table rs ds site spec st ws :
  Release.history site spec eq rs st -> Forall2 describes ds rs ->
  Forall2 (proof_cost ds) rs ws -> Forall PhysicalRelease.aligned (map Release.packet rs) ->
  let N:=length (table++flat_map PhysicalRelease.packet_bytes (map Release.packet rs)) in
  2*pass ds rs ws table (length (Release.common k table rs))<=
  6+32*N*largest ds+2*SymbolicWire.total public_formals ds.
Proof.
  intros H descriptors reads spans N;pose proof (Release.plan_length k table _ _ _ _ H) as K.
  pose proof (bodies_cost ds _ _ (shapes _ _ _ _ H) reads) as B.
  pose proof (PhysicalRelease.unique_source_charge table _ spans) as Q;rewrite map_map in Q;
    change (Release.D table rs+Release.P rs<=N) in Q.
  pose proof (load_cost ds);pose proof (positive ds).
  assert (length ds=length rs) by (clear -descriptors;induction descriptors;cbn;congruence).
  unfold Release.D,PhysicalRelease.physical in *;rewrite length_map in *; unfold pass;nia.
Qed.
Print Assumptions full_replay.


(** Two traversals (compiler and public reconstruction), the numeric writer
    on each side, and the stock target machine. The numeric planner's output
    is exactly the intrinsically scoped stream that the stock theorem checks. *)
Lemma add_costs base writer checker jobs d p n m public :
  1<=m -> d+p<=n -> jobs<=3+7*d+3*p -> writer<=7*jobs ->
  2*base<=6+32*n*m+2*public -> checker<=20*(56+126*n) ->
  2*base+2*writer+checker<=1200+2700*n*m+2*public.
Proof.
  intros M budget plan W A C;assert (n<=n*m) by (transitivity (n*1);[now rewrite Nat.mul_1_r|apply Nat.mul_le_mono_l;lia]).
  rewrite <-Nat.mul_assoc in A |- *;lia.
Qed.
Theorem pipeline k tab rs ds site spec st ws (H:Release.history site spec eq rs st) :
  Forall2 describes ds rs -> Forall2 (proof_cost ds) rs ws -> Forall PhysicalRelease.aligned (map Release.packet rs) ->
  let plan:=Release.common k tab rs in let b:=StockPlan.compile plan (Release.compatible_file spec site rs st k tab H) in
  let code:=WordPlan.measured WordPlan.start plan in let check:=WordBounds.run_records (StockRecords.records (StockPlan.lib b)) in
  let N:=length (tab++flat_map PhysicalRelease.packet_bytes (map Release.packet rs)) in
  rev (WordPlan.output (fst code))=StockPlan.stream b /\ CompactMachine.out check=true /\
  2*pass ds rs ws tab (length plan)+2*snd code+CompactMachine.visits check<=1200+2700*N*largest ds+2*SymbolicWire.total public_formals ds /\
  WordBounds.live_words check<=24*(56+126*N).
Proof.
  intros D W S plan b code check N. pose proof (full_replay k tab rs ds site spec st ws H D W S) as T.
  fold plan N in T;pose proof (WordPlan.work WordPlan.start plan) as [E B];fold code in E,B.
  pose proof (Release.emitted_bounds k tab rs site spec st H (fun _:nat=>1) ltac:(intros;change (1<=16);lia) eq_refl eq_refl S) as [_ [_ [A [V L]]]].
  fold plan b check N in A,V,L. pose proof (Release.plan_length k tab _ _ _ _ H) as P;fold plan in P.
  pose proof (PhysicalRelease.unique_source_charge tab _ S) as Q;rewrite map_map in Q;change (Release.D tab rs+Release.P rs<=N) in Q.
  split;[rewrite E;apply WordPlan.emitted|split;[exact A|split;[|exact L]]]. exact (add_costs _ _ _ _ _ _ _ _ _ (positive ds) Q P B T V).
Qed.
Print Assumptions input_max.
Print Assumptions pipeline.
Print Assumptions metering_total.
