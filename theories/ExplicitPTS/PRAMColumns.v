From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions.
Import ListNotations.

(** A column operation has a single named destination.  Every primitive
    kernel below compiles to named two-input commands on a common store. *)
Record operation:=Put {count:nat; port:nat; formula:form}.
Definition allowed scratch op:=port op<scratch /\safe scratch (formula op).
Definition padded n (a:bank) i:=if i<?n then a i else 0.
Definition assign (s:store) p (a:bank):store:=fun q=>if p=?q then a else s q.
Definition update (op:operation) m:=assign m (port op) (padded (count op) (fun i=>value m i (formula op))).
Definition code scratch op:=let n:=count op in compile n scratch (formula op)++
 [map2 n scratch scratch (port op) L].
Lemma update_correct scratch op m s:allowed scratch op->below scratch m s->
 let cs:=code scratch op in Forall legal_stage (history cs m) /\below scratch (run cs m) (update op s).
Proof.
  destruct op as [n d e];intros [D E] A cs;cbn [port formula] in D,E.
  destruct (evaluate n e scratch m E) as [G [B V]];set (old:=run (compile n scratch e) m);fold old in B,V.
  set (c:=map2 n scratch scratch d L);destruct (map_run n scratch scratch d L old) as [H Z];fold c in H,Z.
  unfold cs,code;cbn [count port formula];rewrite history_app,run_app;fold old c;cbn [history run];split;
    [apply Forall_app;split;auto using Forall_nil,Forall_cons|].
  intros p P i;unfold update,assign;cbn [port count formula];destruct (Nat.eqb_spec d p) as [<-|Different].
  - unfold padded;change d with (destination c);destruct (Nat.ltb_spec i n) as [I|I].
    + change (transition c old d i=value s i e);rewrite (Z _ I);cbn [eval L banks];rewrite V by assumption;apply (agree scratch e E m s A).
    + now apply outside.
  - rewrite untouched by (unfold c;cbn [map2 destination];lia);now rewrite B,A by exact P.
Qed.
Definition weight op:=8*size (formula op)+4.
Lemma operation_cost scratch op:effort (code scratch op)<=count op*weight op /\time (code scratch op)<=weight op.
Proof.
  destruct op as [n d e];unfold code,weight;cbn [count formula port];destruct (compile_cost n e scratch);
  destruct (append_charge (compile n scratch e) [map2 n scratch scratch d L]) as [X Y];rewrite X,Y;
  cbn [time effort map2 width lane_program budget expression_bound L];nia.
Qed.
Fixpoint execute_columns ops m:=match ops with []=>m|op::tail=>execute_columns tail (update op m) end.
Definition commands scratch ops:=flat_map (code scratch) ops.
Theorem columns_linked scratch ops m s:Forall (allowed scratch) ops->below scratch m s->
 let cs:=commands scratch ops in Forall legal_stage (history cs m) /\below scratch (run cs m) (execute_columns ops s).
Proof.
  intros Valid;revert m s;induction Valid as [|op ops O OK IH];intros m s A cs;[split;auto using Forall_nil|].
  destruct (update_correct scratch op m s O A) as [G B];destruct (IH _ _ B) as [H C].
  unfold cs,commands;cbn [flat_map];rewrite history_app,run_app;split;[now apply Forall_app|exact C].
Qed.
Definition total ops:=fold_right (fun op n=>weight op+n) 0 ops.
Theorem columns_cost scratch cap ops:Forall (fun op=>count op<=cap) ops->
 effort (commands scratch ops)<=cap*total ops /\time (commands scratch ops)<=total ops.
Proof.
  induction 1 as [|op ops Size Valid IH];[cbn;lia|].
  unfold commands;cbn [flat_map];fold (commands scratch ops);destruct (append_charge (code scratch op) (commands scratch ops)) as [X Y];
  rewrite X,Y;cbn [total fold_right];pose proof (operation_cost scratch op);unfold total in IH;nia.
Qed.
