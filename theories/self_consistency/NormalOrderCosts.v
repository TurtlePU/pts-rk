(** Exact instrumentation of the original annotated normal-order step.
    Both annotations and bodies are traversed; contraction uses the existing
    costed capture-avoiding substitution, including every binder lift. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSyntaxBounds StandardHeadCosts.

Module NormalOrderCosts.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StandardHeadCosts.StandardHeadCosts.

Fixpoint normal_costed {n} (t : Term nat n) : option (Term nat n)*nat :=
  match t with
  | 𝓤 _|var _=>(None,1)
  | Π A B=>let '(a,c):=normal_costed A in match a with
      Some X=>(Some (Π X B),c+3)
    | None=>let '(b,d):=normal_costed B in (option_map (Π A) b,c+d+3) end
  | lam A B=>let '(a,c):=normal_costed A in match a with
      Some X=>(Some (lam X B),c+3)
    | None=>let '(b,d):=normal_costed B in (option_map (lam A) b,c+d+3) end
  | app f u=>match f with
      lam A b=>let '(v,c):=substCosted b u in (Some v,c+2)
    | _=>let '(a,c):=normal_costed f in match a with
        Some g=>(Some (app g u),c+3)
      | None=>let '(b,d):=normal_costed u in (option_map (app f) b,c+d+3) end end end.

Theorem normal_costed_correct n (t : Term nat n) : fst (normal_costed t)=RkEval.normal_step t.
Proof.
  induction t; try reflexivity.
  - cbn [normal_costed RkEval.normal_step].
    destruct (normal_costed t1) as [[v|] c]; cbn [fst] in IHt1; rewrite <-IHt1; [reflexivity|].
    destruct (normal_costed t2) as [o d]; cbn [fst] in IHt2|-*; now rewrite <-IHt2.
  - cbn [normal_costed RkEval.normal_step].
    destruct (normal_costed t1) as [[v|] c]; cbn [fst] in IHt1; rewrite <-IHt1; [reflexivity|].
    destruct (normal_costed t2) as [o d]; cbn [fst] in IHt2|-*; now rewrite <-IHt2.
  - destruct t1.
    4: { cbn [normal_costed RkEval.normal_step]; pose proof (substCosted_correct t1_2 t2) as E.
         destruct (substCosted t1_2 t2); cbn [fst] in E|-*; now rewrite E. }
    all: match type of IHt1 with fst (normal_costed ?f)=_=>
      change (fst (let '(a,c):=normal_costed f in match a with
        Some g=>(Some (app g t2),c+3)|None=>let '(b,d):=normal_costed t2 in
        (option_map (app f) b,c+d+3) end)=
        match RkEval.normal_step f with Some g=>Some (app g t2)
          |None=>option_map (app f) (RkEval.normal_step t2) end);
      destruct (normal_costed f) as [[v|] c]; cbn [fst] in IHt1;
      rewrite <-IHt1; [reflexivity|]
      end.
    all: destruct (normal_costed t2) as [o d]; cbn [fst] in IHt2|-*; now rewrite <-IHt2.
Qed.

Definition normal_charge s:=s*(head_charge s+5).
Lemma normal_charge_mono s t : s<=t -> normal_charge s<=normal_charge t.
Proof. intro H; unfold normal_charge; apply Nat.mul_le_mono; [exact H|pose proof (head_charge_mono _ _ H); lia]. Qed.

Lemma branches_charge a b c d : c<=normal_charge a -> d<=normal_charge b ->
  c+3<=normal_charge (S (a+b)) /\ c+d+3<=normal_charge (S (a+b)).
Proof.
  intros HC HD; unfold normal_charge in *.
  pose proof (head_charge_mono a (S (a+b)) ltac:(lia)) as HA.
  pose proof (head_charge_mono b (S (a+b)) ltac:(lia)) as HB.
  split; nia.
Qed.

Theorem normal_costed_nodes n (t : Term nat n) : snd (normal_costed t)<=normal_charge (nodes t).
Proof.
  induction t; try solve [cbn [normal_costed nodes snd]; unfold normal_charge,head_charge; lia].
  - pose proof (branches_charge _ _ _ _ IHt1 IHt2) as H.
    cbn [normal_costed nodes]; destruct (normal_costed t1) as [[v|] c],(normal_costed t2) as [o d];
      cbn [snd] in H|-*; lia.
  - pose proof (branches_charge _ _ _ _ IHt1 IHt2) as H.
    cbn [normal_costed nodes]; destruct (normal_costed t1) as [[v|] c],(normal_costed t2) as [o d];
      cbn [snd] in H|-*; lia.
  - destruct t1.
    4: { change (snd (head_costed (app (lam t1_1 t1_2) t2))<=normal_charge (nodes (app (lam t1_1 t1_2) t2))).
         pose proof (head_costed_nodes _ (app (lam t1_1 t1_2) t2)) as H.
         unfold normal_charge; pose proof (nodes_positive (app (lam t1_1 t1_2) t2)); nia. }
    all: match type of IHt1 with snd (normal_costed ?f)<=_=>
      pose proof (branches_charge _ _ _ _ IHt1 IHt2) as H;
      change (snd (let '(a,c):=normal_costed f in match a with Some g=>(Some (app g t2),c+3)
        |None=>let '(b,d):=normal_costed t2 in (option_map (app f) b,c+d+3) end)<=
        normal_charge (S (nodes f+nodes t2)));
      destruct (normal_costed f) as [[v|] c],(normal_costed t2) as [o d]; cbn [snd] in H|-*; lia
      end.
Qed.

Corollary normal_costed_bound n (t : Term nat n) : snd (normal_costed t)<=normal_charge (encodingSize t).
Proof. eapply Nat.le_trans; [apply normal_costed_nodes|apply normal_charge_mono,nodes_encoding]. Qed.

End NormalOrderCosts.
Print Assumptions NormalOrderCosts.normal_costed_correct.
Print Assumptions NormalOrderCosts.normal_charge_mono.
Print Assumptions NormalOrderCosts.branches_charge.
Print Assumptions NormalOrderCosts.normal_costed_nodes.
Print Assumptions NormalOrderCosts.normal_costed_bound.
