From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun.
Import ListNotations.

(** Many read-only columns can appear in a lane formula. This compiler
    evaluates it on the two-port machine, retaining its input banks. *)
Inductive form:=literal (x:nat)|index|load (port:nat) (address:form)|half (a:form)|binary (op:arithmetic) (a b:form).
Fixpoint value (m:store) i e:=match e with literal x=>x|index=>i|load p a=>m p (value m i a)|half a=>value m i a/2
  |binary op a b=>calculate op (value m i a) (value m i b) end.
Definition choose c x y:=let zero:=binary Same c (literal 0) in
  binary Plus (binary Times (binary Same zero (literal 0)) x) (binary Times zero y).
Lemma choose_value m i c x y:value m i (choose c x y)=if value m i c=?0 then value m i y else value m i x.
Proof. unfold choose;cbn [value calculate];destruct (value m i c=?0);cbn;lia. Qed.
Fixpoint safe bound f:=match f with literal _|index=>True|load p a=>p<bound /\safe bound a
  |half a=>safe bound a|binary _ a b=>safe bound a /\ safe bound b end.
Definition below bound (s t:store):=forall p,p<bound->forall i,s p i=t p i.
Lemma agree bound f:safe bound f->forall m s,below bound m s->forall i,value m i f=value s i f.
Proof. induction f;intros S m s E i;cbn [safe] in S;cbn [value];try reflexivity.
  - destruct S as [P A];rewrite (IHf A m s E),E by assumption;reflexivity.
  - now rewrite (IHf S m s E).
  - destruct S as [A B];now rewrite (IHf1 A m s E),(IHf2 B m s E).
Qed.
Lemma lift_safe bound e:safe bound e ->safe (S bound) e.
Proof. induction e;cbn;intuition auto with arith. Qed.
Definition L:=ReadAt LeftBank Lane.
Definition R:=ReadAt RightBank Lane.
Definition map2 n p q dst e:=Command n p q dst (Publish Lane e).
Fixpoint compile n dst e:=match e with
 |literal x=>[map2 n dst dst dst (Const x)]|index=>[map2 n dst dst dst Lane]
 |load p a=>compile n dst a++[map2 n dst p dst (ReadAt RightBank L)]
 |half a=>compile n dst a++[map2 n dst dst dst (Half L)]
 |binary op a b=>compile n dst a++compile n (S dst) b++[map2 n dst (S dst) dst (Calc op L R)] end.
Fixpoint size e:=match e with literal _|index=>1|load _ a|half a=>S (size a)|binary _ a b=>S (size a+size b) end.
Lemma map_run n p q dst e m :let c:=map2 n p q dst e in
 legal_stage (as_stage c m) /\forall i,i<n->transition c m dst i=eval (banks (m p) (m q)) i initialized e.
Proof. intros c;destruct (command_lane c m ltac:(intros;reflexivity)) as [H A];split;[exact H|exact A]. Qed.
Lemma disjoint k p q (m:store):below k p q->below k q m->below k p m.
Proof. intros A B i I j;now rewrite A,B by exact I. Qed.
Lemma map_below n d p q e m:below d (transition (map2 n p q d e) m) m.
Proof. intros i I j;apply untouched;cbn [map2 destination];lia. Qed.
Theorem evaluate n e:forall d m,safe d e->
 let cs:=compile n d e in let final:=run cs m in Forall legal_stage (history cs m) /\below d final m /\
 forall i,i<n->final d i=value m i e.
Proof.
  induction e as [x| |p a IH|a IH|op a IH b J];intros d m S cs final.
  - destruct (map_run n d d d (Const x) m) as [G E];split;[constructor;[exact G|constructor]|];split;[apply map_below|exact E].
  - destruct (map_run n d d d Lane m) as [G E];split;[constructor;[exact G|constructor]|];split;[apply map_below|exact E].
  - destruct S as [P S];destruct (IH d m S) as [G [B E]];set (s:=run (compile n d a) m);fold s in E,B.
    destruct (map_run n d p d (ReadAt RightBank L) s) as [K Out].
    unfold final,cs;cbn [compile];rewrite history_app,run_app;fold s;cbn [run history];split;[apply Forall_app;split;auto using Forall_nil,Forall_cons|].
    split;[exact (disjoint _ _ _ _ (map_below _ _ _ _ _ _) B)|];intros i I;rewrite Out by auto;cbn [eval banks L value];rewrite E,B by assumption;reflexivity.
  - destruct (IH d m S) as [G [B E]];set (s:=run (compile n d a) m);fold s in E,B.
    destruct (map_run n d d d (Half L) s) as [K Out].
    unfold final,cs;cbn [compile];rewrite history_app,run_app;fold s;cbn [run history];split;[apply Forall_app;split;auto using Forall_nil,Forall_cons|].
    split;[exact (disjoint _ _ _ _ (map_below _ _ _ _ _ _) B)|];intros i I;rewrite Out by auto;cbn [eval banks L value];now rewrite E by exact I.
  - destruct S as [A B];destruct (IH d m A) as [G [Ka X]];set (s:=run (compile n d a) m);fold s in X,Ka.
    destruct (J (Datatypes.S d) s (lift_safe d b B)) as [H [Kb Y]];set (t:=run (compile n (Datatypes.S d) b) s);fold t in Kb,Y.
    destruct (map_run n d (Datatypes.S d) d (Calc op L R) t) as [K Out].
    unfold final,cs;cbn [compile];rewrite !history_app,!run_app;fold s t;cbn [run history];split;
      [apply Forall_app;split;[exact G|apply Forall_app;split;auto using Forall_cons,Forall_nil]|].
    split;[eapply disjoint;[apply map_below|intros p P i;rewrite Kb,Ka by lia;reflexivity]|].
    intros i I;rewrite Out by auto;cbn [eval banks L R value];rewrite Y,(Kb d),X by lia;now rewrite (agree d b B s m Ka).
Qed.
Theorem compile_cost n e:forall d,effort (compile n d e)<=8*n*size e /\time (compile n d e)<=8*size e.
Proof.
  induction e;intro d;cbn [compile size];try solve [cbn [map2 effort time budget lane_program expression_bound width];lia].
  all: repeat match goal with H:forall d,_ /\ _ |-_=>
    first [let A:=fresh in let B:=fresh in destruct (H d) as [A B];destruct (H (S d));clear H] end.
  all: repeat match goal with |-context[effort (?u++?v)]=>destruct (append_charge u v) as [U V];rewrite U,V;clear U V end;
    cbn [map2 effort time budget lane_program expression_bound width L R];nia.
Qed.
