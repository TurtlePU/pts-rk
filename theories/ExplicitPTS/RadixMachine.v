From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMRadix PRAMProgram PRAMState RankBlocks.
Import ListNotations.

(** Wire a proved scatter into the named-bank machine. Equality is
    required only at running lanes and is about issued writes. *)
Lemma implements c m s : legal_stage s ->width c=lanes s ->
  (forall i,i<width c ->execute (incoming m c) i initialized (lane_program c)=write_at s i) ->
  legal_stage (as_stage c m) /\ forall i,i<width c ->transition c m (destination c) i=output s i.
Proof.
  intros L N E;set (s':=Stage (width c) (incoming m c) (lane_program c) (output s)).
  assert (S:legal_stage s').
  { destruct L as [P U];split;unfold write_at;cbn [s' lanes output inputs local];intros.
    - rewrite !E by auto;rewrite N;apply P;lia.
    - change (fst (execute (incoming m c) i initialized (lane_program c))=fst (execute (incoming m c) j initialized (lane_program c))) in H1.
      rewrite !E in H1 by auto;apply U;lia || assumption. }
  assert (Q:forall i,i<width c ->transition c m (destination c) i=output s i).
  { intros i I;unfold transition;rewrite Nat.eqb_refl;apply (barrier_exact s' i S I). }
  split;auto;split;unfold write_at;cbn [as_stage local inputs output lanes];intros.
  - rewrite E by auto;pose proof (proj1 L i ltac:(lia)) as [B V];split;[lia|now rewrite Q by lia].
  - rewrite !E in H1 by auto;apply (proj2 L);lia || assumption.
Qed.
Definition agrees n (f g:bank):=forall i,i<n->f i=g i.
Lemma scan_same n f g k : agrees n f g ->agrees n (scan f k) (scan g k).
Proof.
  intros A;induction k;[exact A|];intros i I;cbn [scan];unfold scan_round;destruct (_<=?_);rewrite !IHk by lia;reflexivity.
Qed.
Lemma before_same n f g k : agrees n f g ->k<=n->before f k=before g k.
Proof. intros M K;destruct k;cbn [before];auto with arith. Qed.
Definition flags n p q r:=Command n p p q (zero_indicator r).
Definition scatter n p q r:=Command n p q p (scatter_code n r).
Definition partition_pass n p q r:=flags n p q r::scan_commands n q (scan_depth n)++[scatter n p q r].
Fixpoint sorting n p q w:=match w with 0=>[]|S r=>sorting n p q r++partition_pass n p q r end.
Lemma other_scans n q p r m : p<>q -> forall i,run (scan_commands n q r) m p i=m p i.
Proof.
  intros N;apply prefix_retained;induction r;cbn [scan_commands];[constructor|];apply Forall_app;split;auto;repeat constructor;cbn [add_round destination];congruence.
Qed.
Lemma pass_value p q r xs m : p<>q ->let n:=length xs in agrees n (m p) (array xs) ->
  let cs:=partition_pass n p q r in let out:=partition_bank (fun x=>Nat.testbit x r) xs in
  agrees n (run cs m p) (array out) /\ Forall legal_stage (history cs m) /\
  work (history cs m)<=n*(40+16*scan_depth n) /\ span (history cs m)<=40+16*scan_depth n.
Proof.
  intros N n A;set (s:=flags n p q r);set (m0:=transition s m).
  destruct (implements s m (indicator_stage r xs) (indicator_legal _ _) eq_refl) as [L V].
  { intros i I;cbn [s flags incoming lane_program right_port left_port indicator_stage write_at inputs local execute eval zero_indicator bitE calculate banks];
    rewrite (A i I);reflexivity. }
  set (sc:=scan_commands n q (scan_depth n)).
  destruct (scan_linked n q (scan_depth n) m0) as [C [J [W T]]];fold sc in C,J,W,T.
  set (m1:=run sc m0);set (d:=scatter n p q r);set (bit:=fun x=>Nat.testbit x r).
  assert (Left:agrees n (m1 p) (array xs)).
  { intros i I;unfold m1,sc;rewrite other_scans by auto;unfold m0,transition;change (destination s) with q;rewrite (proj2 (Nat.eqb_neq _ _) N);auto. }
  assert (Right:agrees n (m1 q) (scan (zeros (lane_bit bit xs)) (scan_depth n))).
  { intros i I;unfold m1;rewrite (C i I);apply (scan_same n);[intros j B;exact (V j B)|exact I]. }
  destruct (implements d m1 (scatter_stage r xs) (scatter_legal _ _) eq_refl) as [D Out].
  { intros i I;unfold write_at;cbn [d scatter scatter_stage incoming lane_program right_port left_port inputs local execute eval scatter_code bitE plusE minusE calculate banks];
    rewrite (Left i I);repeat rewrite before_value with (v:=i) by reflexivity;
    repeat rewrite before_value with (v:=n) by reflexivity.
    cbn [banks];fold n bit;change (i<n) in I;rewrite !(before_same n (m1 q) _ _ Right) by lia;
    repeat match goal with |-context[eval ?mem ?lane ?regs (beforeE ?e)]=>rewrite (before_value e (eval mem lane regs e) mem lane regs eq_refl) end;reflexivity. }
  unfold partition_pass;fold s d sc;cbn [run history];fold m0;rewrite run_app,history_app;fold m1;cbn [run history].
  split;[exact Out|];split;[constructor;auto;apply Forall_app;split;auto|].
  pose proof (stage_work_bound (as_stage s m));pose proof (stage_span_bound (as_stage s m));
  pose proof (stage_work_bound (as_stage d m1));pose proof (stage_span_bound (as_stage d m1)).
  cbn [s d flags scatter as_stage local lanes lane_program width zero_indicator scatter_code bitE plusE minusE beforeE eqE budget expression_bound Nat.add Nat.max] in H,H0,H1,H2.
  rewrite work_cons,work_app,work_cons,span_cons,span_app,span_cons;change (work []) with 0;change (span []) with 0;nia.
Qed.
Theorem radix_run p q w xs m : p<>q ->let n:=length xs in agrees n (m p) (array xs) ->
  let cs:=sorting n p q w in agrees n (run cs m p) (array (radix w xs)) /\
  Forall legal_stage (history cs m) /\ work (history cs m)<=n*w*(40+16*scan_depth n) /\ span (history cs m)<=w*(40+16*scan_depth n).
Proof.
  intros N n A;induction w as [|r [I [L [W T]]]];[cbn [sorting radix run history work span fold_right];split;[auto|split;[constructor|split;lia]]|].
  set (pre:=sorting n p q r) in *;set (m0:=run pre m) in *.
  pose proof (Permutation_length (radix_permutation r xs)) as Eq;fold n in Eq.
  pose proof (pass_value p q r (radix r xs) m0 N) as K;rewrite <-Eq in K;destruct (K I) as [V [J [X Y]]].
  cbn [sorting radix];fold pre;rewrite run_app,history_app;fold m0;split;auto;rewrite Forall_app,work_app,span_app;intuition nia.
Qed.
