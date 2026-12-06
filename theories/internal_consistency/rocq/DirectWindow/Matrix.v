From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require ArithmeticCutCheckerTrace.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground.
Import E.
Lemma atom_read r v a :
 read r v (S.relativize D.domain (embed_atom a))=Observation.atom_value v a.
Proof. rewrite S.relativize_atom. destruct a;reflexivity. Qed.

Theorem at_matrix f : forall n r v, inside n v -> radius n<=r ->
 (read r v (S.relativize D.domain (embed f))=true <-> Observation.eval f v=true).
Proof.
 induction f as [a| |f1 IHf1 f2 IHf2|f1 IHf1 f2 IHf2|f1 IHf1 f2 IHf2|n0 f IHf|n0 f IHf];intros n r v env paid.
 - cbn [embed Observation.eval];now rewrite atom_read.
 - reflexivity.
 - cbn [embed S.relativize Observation.eval]. rewrite imp_read.
   rewrite (IHf1 n r v env paid),(IHf2 n r v env paid).
   destruct (Observation.eval f1 v),(Observation.eval f2 v);intuition discriminate.
 - cbn [embed S.relativize Observation.eval];rewrite and_read,Bool.andb_true_iff,
   (IHf1 n r v env paid),(IHf2 n r v env paid);tauto.
 - cbn [embed S.relativize Observation.eval read];rewrite !Bool.orb_true_iff,
   (IHf1 n r v env paid),(IHf2 n r v env paid);tauto.
 - cbn [embed BAll S.relativize Observation.eval].
   rewrite all_read,Observation.scan_true. pose proof(proj1(covers n)).
   split.
   + intros all x bound. assert (xn:x<=n) by (specialize(env n0);lia).
     apply (proj1 (IHf n r _ (extend_inside n v x env xn) paid)).
     specialize(all x ltac:(lia));rewrite !imp_read,bound_read in all.
     apply all;[exact (membership n r (extend x v) 0 ltac:(lia) paid xn)|exact bound].
   + intros all x hx. rewrite !imp_read,bound_read;intros _ bound.
     change (x<=v n0) in bound. assert(xn:x<=n) by (specialize(env n0);lia).
     apply (proj2(IHf n r _ (extend_inside n v x env xn) paid)),all,bound.
 - cbn [embed BEx S.relativize Observation.eval].
   rewrite ex_read,Observation.scan_some. pose proof(proj1(covers n)).
   split.
   + intros [x [hx row]]. rewrite !and_read,bound_read in row.
     destruct row as [_ [bound row]]. change(x<=v n0) in bound.
     assert(xn:x<=n)by(specialize(env n0);lia). exists x;split;[exact bound|].
     apply (proj1(IHf n r _ (extend_inside n v x env xn) paid)),row.
   + intros [x [bound row]]. assert (xn:x<=n) by (specialize(env n0);lia).
     exists x;split;[lia|]. rewrite !and_read,bound_read;split.
     * exact (membership n r (extend x v) 0 ltac:(lia) paid xn).
     * split;[exact bound|]. apply (proj2(IHf n r _ (extend_inside n v x env xn) paid)),row.
Qed.

Definition pair_radius p w := radius (Nat.max p w).
Definition negative f := S.relativize D.domain (All (All (Not (embed f)))).
Theorem countertable f p w (accept:Observation.accepts f p w=true) :
 read (pair_radius p w) (fun _=>0) (negative f)=false.
Proof.
 pose (n:=Nat.max p w). pose proof(proj1(covers n)).
 assert(hp:p<=n)by(unfold n;lia). assert(hw:w<=n)by(unfold n;lia).
 destruct(read _ _ _)eqn:result;[|reflexivity]. exfalso.
 unfold negative in result. cbn [S.relativize] in result.
 rewrite all_read in result. specialize(result p ltac:(change(p<=radius n);lia)).
 rewrite imp_read in result. specialize(result (membership n (radius n) (extend p (fun _=>0)) 0 ltac:(lia) ltac:(lia) hp)).
 rewrite all_read in result. specialize(result w ltac:(change(w<=radius n);lia)).
 rewrite imp_read in result. specialize(result(membership n (radius n) (Observation.environment p w) 0 ltac:(lia) ltac:(lia) hw)).
 cbn [Not S.relativize] in result. rewrite imp_read in result.
 apply Bool.diff_false_true. apply result.
 apply (at_matrix f n (radius n) (Observation.environment p w));auto.
 intros [|[|i]];cbn [Observation.environment extend];lia.
Qed.
Definition bottom := countertable Observation.Published.A.
Definition identity := countertable Observation.Published.ProofTrace Observation.identity_code
  (proj1_sig Observation.identity_trace) (proj2_sig Observation.identity_trace).
Print Assumptions at_matrix.
Print Assumptions bottom.
Print Assumptions identity.
