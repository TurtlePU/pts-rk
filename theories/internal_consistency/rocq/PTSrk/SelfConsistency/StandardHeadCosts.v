(** Instrumented original head evaluation. Substitution is Runtime.substCosted,
    which charges every constructor and binder lift. These are the repository's
    word-operation costs, not machine timings or a unit-cost substitution. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates PositiveNormalizationSyntaxBounds
  StandardReductionPrograms StandardWitnessBounds.

Module StandardHeadCosts.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessBounds.StandardWitnessBounds.

Fixpoint head_costed {n} (t : Term nat n) : option (Term nat n)*nat :=
  match t with
  | app f u=>match f with
      lam A b=>let '(v,c):=substCosted b u in (Some v,c+2)
    | _=>let '(o,c):=head_costed f in (option_map (fun g=>app g u) o,c+2) end
  | _=>(None,1) end.

Theorem head_costed_correct n (t : Term nat n) : fst (head_costed t)=RkEval.head_step t.
Proof.
  induction t; try reflexivity; destruct t1; try reflexivity.
  - cbn [head_costed RkEval.head_step].
    pose proof (substCosted_correct t1_2 t2); destruct (substCosted t1_2 t2); cbn in *; now f_equal.
  - change (fst (let '(o,c):=head_costed (app t1_1 t1_2) in
      (option_map (fun g=>app g t2) o,c+2))=option_map (fun g=>app g t2) (RkEval.head_step (app t1_1 t1_2))).
    destruct (head_costed (app t1_1 t1_2)); cbn [fst] in IHt1|-*; now rewrite IHt1.
Qed.

Definition head_charge s := 2*s+target_primitive_bound s+2.

Lemma head_charge_mono s t : s<=t -> head_charge s<=head_charge t.
Proof. intro H; pose proof (target_primitive_mono _ _ H); unfold head_charge; lia. Qed.

Theorem head_costed_nodes n (t : Term nat n) : snd (head_costed t)<=head_charge (nodes t).
Proof.
  induction t; try solve [cbn [head_costed snd]; unfold head_charge; lia].
  destruct t1; try solve [cbn [head_costed snd]; unfold head_charge; cbn [nodes]; lia].
  - pose proof (witness_target_costed_bound (WBeta (NAtomic ASort) (NAtomic ASort)) _ (app (lam t1_1 t1_2) t2)) as H.
    cbn [head_costed witness_target_costed witness_depth] in H|-*.
    destruct (substCosted t1_2 t2) as [v c]; cbn [snd] in H|-*.
    rewrite ?Nat.mul_1_l in H; unfold head_charge; lia.
  - change (snd (let '(o,c):=head_costed (app t1_1 t1_2) in
      (option_map (fun g=>app g t2) o,c+2))<=head_charge (nodes (app (app t1_1 t1_2) t2))).
    destruct (head_costed (app t1_1 t1_2)) as [o c]; cbn [snd] in IHt1|-*.
    pose proof (target_primitive_mono (nodes (app t1_1 t1_2)) (nodes (app (app t1_1 t1_2) t2)) ltac:(cbn [nodes]; lia)).
    unfold head_charge in *; cbn [nodes] in *; lia.
Qed.

Theorem head_costed_bound n (t : Term nat n) : snd (head_costed t)<=head_charge (encodingSize t).
Proof. eapply Nat.le_trans; [apply head_costed_nodes|apply head_charge_mono,nodes_encoding]. Qed.

Fixpoint head_run_costed k {n} (t : Term nat n) : option (Term nat n)*nat :=
  match k with
  | 0=>(Some t,1)
  | S j=>let '(o,c):=head_costed t in match o with
      None=>(None,c+1)
    | Some u=>let '(v,d):=head_run_costed j u in (v,c+d+1) end end.

Theorem head_run_costed_correct k : forall n (t : Term nat n),
  fst (head_run_costed k t)=head_run k t.
Proof.
  induction k as [|k IH]; intros n t; [reflexivity|].
  cbn [head_run_costed head_run]; pose proof (head_costed_correct _ t) as E.
  destruct (head_costed t) as [[u|] c]; cbn [fst] in E; rewrite <- E; [|reflexivity].
  pose proof (IH _ u); destruct (head_run_costed k u); cbn [fst] in *; assumption.
Qed.

Lemma head_run_encoding k n (t u : Term nat n) : head_run k t=Some u ->
  encodingSize u<=encodingSize t^(3^k).
Proof.
  intro E; destruct (head_run_complete _ _ _ _ E) as [h Hh].
  pose proof (walk_encoding _ _ _ _ (head_walk _ _ _ h)) as H; now rewrite Hh in H.
Qed.

Lemma power_inflates s k : 1<=s -> s<=s^(3^k).
Proof.
  intro HS; replace s with (s^1) at 1 by apply Nat.pow_1_r.
  apply Nat.pow_le_mono_r; [lia|pose proof (Nat.pow_nonzero 3 k ltac:(lia)); lia].
Qed.

Theorem head_run_costed_bound k : forall n (t u : Term nat n), head_run k t=Some u ->
  snd (head_run_costed k t)<=S k*(head_charge (encodingSize t^(3^k))+1).
Proof.
  induction k as [|k IH]; intros n t u E.
  - cbn [head_run_costed snd]; lia.
  - cbn [head_run] in E; destruct (RkEval.head_step t) as [v|] eqn:EV; try discriminate.
    pose proof (IH _ _ _ E) as HC.
    pose proof (head_costed_correct _ t) as EC; pose proof (head_costed_bound _ t) as HS.
    pose proof (head_run_costed_correct k _ v) as ER.
    cbn [head_run_costed]; destruct (head_costed t) as [o c]; cbn [fst snd] in EC,HS; rewrite EV in EC; subst o.
    destruct (head_run_costed k v) as [out d]; cbn [snd fst] in HC,ER|-*.
    assert (HP : encodingSize v^(3^k)<=encodingSize t^(3^(S k))).
    { apply (powered_budget _ _ 1 k (S k)); [apply encoding_positive| |lia].
      change (encodingSize v<=encodingSize t^3); apply step_encoding,RkEval.head_step_sound,EV. }
    pose proof (head_charge_mono _ _ HP) as HP'.
    pose proof (head_charge_mono _ _ (power_inflates (encodingSize t) (S k) (encoding_positive _ t))) as HT.
    nia.
Qed.

End StandardHeadCosts.
Print Assumptions StandardHeadCosts.head_costed_correct.
Print Assumptions StandardHeadCosts.head_charge_mono.
Print Assumptions StandardHeadCosts.head_costed_nodes.
Print Assumptions StandardHeadCosts.head_costed_bound.
Print Assumptions StandardHeadCosts.head_run_costed_correct.
Print Assumptions StandardHeadCosts.head_run_encoding.
Print Assumptions StandardHeadCosts.power_inflates.
Print Assumptions StandardHeadCosts.head_run_costed_bound.
