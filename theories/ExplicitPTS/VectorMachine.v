From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork BatchMemory PRAMProgram.

(** Pointwise arithmetic and masks are local lane maps. A remote read
    performs multicast and takes the right half of the routed replies.
    On an out-of-range address it returns the bank's specified default. *)
Definition vector h := Routing.bank nat h.
Definition const h (x:nat) := @tabulate _ h (fun _=>x).
Definition unary {A B h} (f:A->B) (v:Routing.bank A h) := tabulate h (fun i=>f (read v i)).
Definition binary {A B C h} (f:A->B->C) (x:Routing.bank A h) (y:Routing.bank B h) :=
  tabulate h (fun i=>f (read x i) (read y i)).
Definition mask {A h} (flag:vector h) (x y:Routing.bank A h) :=
  tabulate h (fun i=>if read flag i =? 0 then read y i else read x i).
Definition fetched {h} def (mem addrs:vector h) := unary (fun r => match snd r with Some v => v | None => def end)
  (right_bank (gather mem addrs)).
Definition lookup {h} (m : vector h) fallback i := match BatchMemory.fetch m i with Some x=>x | None=>fallback end.
Lemma right_at {A h} (v : Routing.bank A (S h)) i :
  read (right_bank v) i = read v (i+2^h).
Proof. dependent elimination v as [fork l r]; cbn [right_bank];symmetry;apply read_r. Qed.
Lemma fetched_exact {h} d (m a : vector h) i : i<2^h -> read (fetched d m a) i = lookup m d (read a i).
Proof.
  intro I; unfold fetched,unary;rewrite tabulate_read by auto;rewrite right_at, gather_exact by (rewrite Nat.pow_succ_r';lia).
  cbn [snd];unfold source_value;destruct (Nat.ltb_spec0 (i+2^h) (2^h));[lia|];replace (i+2^h-2^h) with i by lia;reflexivity.
Qed.
Definition regs h := reg -> vector h.
Definition local_regs {h} (r:regs h) i := fun j=>read (r j) i.
Definition set {h} (r:regs h) k v : regs h := fun j=>
  match k,j with LowReg,LowReg | HighReg,HighReg | MidReg,MidReg | KeyReg,KeyReg | PivotReg,PivotReg=>v | _,_=>r j end.
Lemma set_local {h} (r:regs h) k v i j : local_regs (set r k v) i j = setreg k (read v i) (local_regs r i) j.
Proof. destruct k,j;reflexivity. Qed.
Fixpoint expression {h} (m:source->vector h) (def:source->nat) (r:regs h) e :=
  match e with Const x=>const h x | Lane=>tabulate h (fun i=>i) | Var j=>r j
  | Half a=>unary (fun x=>x/2) (expression m def r a)
  | ReadAt src a=>fetched (def src) (m src) (expression m def r a)
  | Calc op a b=>binary (calculate op) (expression m def r a) (expression m def r b)
  | Select c a b=>mask (expression m def r c) (expression m def r a) (expression m def r b) end.
Lemma expression_exact {h} (m:source->vector h) d r e : forall i, i<2^h ->
  read (expression m d r e) i = eval (fun s=>lookup (m s) (d s)) i (local_regs r i) e.
Proof.
  induction e;intros i I;cbn [expression eval];unfold const,unary,binary,mask;
    rewrite ?tabulate_read,?fetched_exact,?IHe,?IHe1,?IHe2,?IHe3 by auto;reflexivity.
Qed.
Fixpoint program_eval {h} (m:source->vector h) d (r:regs h) p : Routing.bank (nat*nat) h :=
  match p with Publish a v=>binary pair (expression m d r a) (expression m d r v)
  | Assign k e tail=>program_eval m d (set r k (expression m d r e)) tail
  | Branch c y n=>mask (expression m d r c) (program_eval m d r y) (program_eval m d r n) end.
Lemma eval_registers m i a b (E:forall j,a j=b j) e : eval m i a e=eval m i b e.
Proof. induction e;cbn [eval];rewrite ?IHe,?IHe1,?IHe2,?IHe3;auto. Qed.
Lemma run_registers m i p : forall a b, (forall j,a j=b j) -> execute m i a p=execute m i b p.
Proof.
  induction p;intros a b E;cbn [execute];repeat rewrite (eval_registers _ _ _ _ E);[reflexivity| |].
  - apply IHp;intro j;destruct r,j;cbn [setreg];auto.
  - destruct (_ =? 0);auto.
Qed.
Lemma program_exact {h} (m:source->vector h) d p : forall r i, i<2^h ->
  read (program_eval m d r p) i=execute (fun s=>lookup (m s) (d s)) i (local_regs r i) p.
Proof.
  induction p;intros rho i I;cbn [program_eval execute];unfold binary,mask;
    rewrite ?tabulate_read,?expression_exact,?IHp,?IHp1,?IHp2 by auto;try reflexivity.
  apply run_registers;intro j;rewrite set_local, expression_exact by auto;reflexivity.
Qed.
Definition padded_writes {h} n (rows:Routing.bank (nat*nat) h) :=
  tabulate h (fun i=>if i <? n then read rows i else (i,0)).
Definition start h : regs h := fun _=>const h 0.
Lemma from_zero {h} i : i<2^h -> forall j, local_regs (start h) i j=initialized j.
Proof. intros I j;unfold local_regs,start,const;rewrite tabulate_read by auto;reflexivity. Qed.
Definition stage_run {h} n (m:source->vector h) d p :=
  return_home (padded_writes n (program_eval m d (start h) p)).
Theorem vector_stage {h} n (m:source->vector h) d p output : n<=2^h ->
  legal_stage (Stage n (fun s=>lookup (m s) (d s)) p output) ->
  forall i, i<n -> snd (read (stage_run n m d p) i)=output i.
Proof.
  intros N [proper exclusive];set (mm:=fun s=>lookup (m s) (d s)) in *.
  set (rows:=padded_writes n (program_eval m d (start h) p)).
  assert (W : forall i, i<2^h -> read rows i=if i <? n then execute mm i initialized p else (i,0)).
  { intros i I;unfold rows,padded_writes;rewrite tabulate_read by auto;destruct (i <? n);auto.
    rewrite program_exact by auto;apply run_registers,from_zero;auto. }
  cbn [lanes PRAMProgram.output] in proper,exclusive;unfold write_at in proper,exclusive;cbn [inputs local] in proper,exclusive.
  assert (B : forall i, i<2^h -> fst (read rows i)<2^h).
  { intros i I;rewrite W by auto;destruct (Nat.ltb_spec0 i n);simpl;auto; specialize (proper i l);lia. }
  assert (J : forall i j, i<2^h -> j<2^h -> fst (read rows i)=fst (read rows j) -> i=j).
  { intros i j I K;rewrite !W by auto;destruct (Nat.ltb_spec0 i n), (Nat.ltb_spec0 j n);cbn [fst];eauto.
    - specialize (proper i l);lia.
    - specialize (proper j l);lia. }
  intros i I;destruct (injective_onto _ _ B J i ltac:(lia)) as [u [U E]].
  pose proof (scatter_exact rows B J u U) as R;rewrite E in R;unfold stage_run;fold rows;rewrite R,W by auto;
    rewrite W in E by auto;destruct (Nat.ltb_spec0 u n);[|cbn [fst] in E;lia].
  specialize (proper u l);rewrite <-E;intuition.
Qed.
