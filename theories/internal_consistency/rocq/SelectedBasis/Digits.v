(** Bounded assignment words. A binder drops only the oldest digit. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Uniform Require FiniteTable Validation.
From ModelData Require Table.
From ModelTruth Require AlgebraSeed.
From HierarchyTest Require Arithmetic.
Module Data := ModelData.Table.
Local Abbreviation count := AlgebraSeed.count.
Fixpoint digit d e i := match i with
 | 0 => e mod S d | S j => digit d (e / S d) j end.
Lemma in_domain d i : forall e,digit d e i<=d.
Proof. induction i;intro;cbn [digit];[pose proof(Nat.mod_upper_bound e (S d) ltac:(lia));lia|apply IHi]. Qed.
Lemma whole_period d : forall w i e t,i<w ->
 digit d (e+t*count d w) i=digit d e i.
Proof.
 induction w as [|w ih];intros i e t room;[lia|].
 replace (t*count d (S w)) with ((t*count d w)*(S d)) by (unfold count;cbn [Nat.pow];nia).
 destruct i;cbn [digit].
 - now rewrite Nat.Div0.mod_add.
 - rewrite Nat.div_add by lia;apply ih;lia.
Qed.
Lemma trim d w i e (fits:i<w) :
 digit d (e mod count d w) i=digit d e i.
Proof.
 pose proof(Nat.div_mod e(count d w) ltac:(pose proof(AlgebraSeed.counts d w);lia)) as dec.
 replace e with ((e mod count d w)+(e/count d w)*count d w) at 2 by lia.
 symmetry;apply whole_period,fits.
Qed.
Theorem pushed_head d s e x (fit:x<=d):
 digit d (AlgebraSeed.pushed d (S s)e x) 0=x.
Proof. unfold AlgebraSeed.pushed;rewrite trim by lia;cbn [digit].
 rewrite(Nat.mul_comm (S d) e),Nat.Div0.mod_add,Nat.mod_small;lia. Qed.
Theorem pushed_tail d s e x i (fit:x<=d)(room:S i<=s):
 digit d (AlgebraSeed.pushed d (S s)e x)(S i)=digit d e i.
Proof. unfold AlgebraSeed.pushed;rewrite trim by lia;cbn [digit].
 rewrite(Nat.mul_comm (S d) e),Nat.div_add,Nat.div_small by lia;reflexivity. Qed.
Definition board d s := FiniteTable.address (count d (S s)) s + d.
Definition period d s := Data.period (board d s).
Definition data d s :=
 let E:=count d (S s) in
 Data.payload (board d s) (fun u x =>
   existsb (fun e=>existsb(fun i=>(FiniteTable.address e i=?u) && (digit d e i=?x))
        (List.seq 0 (S s))) (List.seq 0 E)).
Lemma height_above j : j<Data.size j.
Proof. unfold Data.size;pose proof(Arithmetic.height_le j);pose proof(AppendixA.FiniteCodes.tower_step j);lia. Qed.
Theorem lookup d s e i x (env:e<count d (S s))(slot:i<=s)(val:x<=d) :
 Validation.entry (period d s)(data d s)(FiniteTable.address e i)x <-> digit d e i=x.
Proof.
 unfold Validation.entry,period,data;cbv zeta;rewrite Data.read.
 - rewrite existsb_exists. split.
   + intros [env' [_ hit]];apply existsb_exists in hit as[j [_ hit]].
     apply andb_true_iff in hit as[a b];apply Nat.eqb_eq in a,b.
     apply FiniteTable.address_inj in a as[-> ->];exact b.
   + intro found;exists e;split;[apply in_seq;lia|].
     apply existsb_exists;exists i;split;[apply in_seq;lia|now rewrite Nat.eqb_refl,found,Nat.eqb_refl].
 - apply Nat.le_lt_trans with (m:=board d s);[unfold board,FiniteTable.address;nia|apply height_above].
 - apply Nat.le_lt_trans with (m:=board d s);[unfold board;lia|apply height_above].
Qed.
Print Assumptions pushed_tail.
Print Assumptions lookup.
