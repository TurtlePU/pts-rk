(** Elementary bounds for encoded standard witnesses and counted original
    reduction. The size parameter counts original term nodes; no typing or
    normal-form existence is a premise of these bounds. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes StandardReduction
  StandardReductionPrograms ReadbackScriptBounds PositiveNormalizationReductionProfile
  PositiveNormalizationSyntaxBounds.

Module StandardWitnessBounds.
Import StandardReduction.StandardReduction StandardReductionPrograms.StandardReductionPrograms
  ReadbackScriptBounds.ReadbackScriptBounds PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Lemma head_walk n t u (h : @Head n t u) : Steps (head_count h) t u.
Proof.
  induction h; cbn [head_count]; [constructor|].
  econstructor; [apply RkEval.head_step_sound; exact e|exact IHh].
Qed.

Lemma binary_walk m l n (F : Term nat m -> Term nat l -> Term nat n) :
  (forall a b c,step nat m a b -> step nat n (F a c) (F b c)) ->
  (forall a b c,step nat l a b -> step nat n (F c a) (F c b)) ->
  forall k j a b c d, Steps k a b -> Steps j c d -> Steps (k+j) (F a c) (F b d).
Proof.
  intros HL HR k j a b c d P Q; eapply steps_append.
  - apply (steps_map _ _ (fun x=>F x c)); [intros; apply HL; assumption|exact P].
  - apply (steps_map _ _ (F b)); [intros; apply HR; assumption|exact Q].
Qed.

Theorem standard_walk n t u (p : @Std n t u) : Steps (count p) t u.
Proof.
  induction p; cbn [count]; try apply head_walk.
  all: replace (head_count h+count p1+count p2) with (head_count h+(count p1+count p2)) by lia.
  all: eapply steps_append; [exact (head_walk _ _ _ h)|].
  - eapply (binary_walk _ _ _ (@Π nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact IHp1|exact IHp2].
  - eapply (binary_walk _ _ _ (@lam nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact IHp1|exact IHp2].
  - eapply (binary_walk _ _ _ (@app nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact IHp1|exact IHp2].
Qed.

Theorem walk_nodes n k (t u : Term nat n) : Steps k t u -> nodes u<=nodes t^(2^k).
Proof.
  intro H; induction H; [cbn [Nat.pow]; lia|].
  eapply Nat.le_trans; [exact IHSteps|].
  pose proof (Nat.pow_le_mono_l _ _ (2^k) (one_step_nodes _ _ _ H)) as E.
  rewrite <- Nat.pow_mul_r in E; change (nodes v^(2^k)<=nodes t^(2^(S k))) in E; exact E.
Qed.

Theorem standard_nodes n t u (p : @Std n t u) : nodes u<=nodes t^(2^count p).
Proof. apply walk_nodes,standard_walk. Qed.

Theorem witness_bound n t u (p : @Std n t u) :
  code_size (encode (program_of_standard p))<=5*nodes t^(2^count p)+2*count p.
Proof. pose proof (standard_code_size _ _ _ p); pose proof (standard_nodes _ _ _ p); lia. Qed.

Lemma walk_nodes_mono n k (t u : Term nat n) M K :
  Steps k t u -> nodes t<=M -> k<=K -> nodes u<=M^(2^K).
Proof.
  intros H HM HK; eapply Nat.le_trans; [apply walk_nodes; exact H|].
  eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HM|].
  apply Nat.pow_le_mono_r; [pose proof (nodes_positive t); lia|].
  apply Nat.pow_le_mono_r; lia.
Qed.

Corollary witnessed_execution_bound p n (t u : Term nat n) : execute p t=Some u ->
  exists q : Std t u,count q=steps p /\
    code_size (encode (program_of_standard q))<=5*nodes t^(2^steps p)+2*steps p.
Proof.
  intro E; destruct (execution_complete _ _ _ _ E) as [q Hq].
  exists q; split; [exact Hq|].
  pose proof (witness_bound _ _ _ q); now rewrite Hq in H.
Qed.

Lemma step_encoding n (t u : Term nat n) : step nat n t u -> encodingSize u<=encodingSize t^3.
Proof.
  intro H; induction H; cbn [encodingSize Nat.pow] in *; try nia.
  pose proof (encoding_subst_at 0 n f t) as E.
  pose proof (nodes_encoding _ f); pose proof (nodes_encoding _ t).
  change (encodingSize (subst f t)<=encodingSize f*(encodingSize t+0+1+nodes t*nodes f)) in E.
  assert (HP : nodes t*nodes f<=encodingSize t*encodingSize f)
    by (apply Nat.mul_le_mono; apply nodes_encoding).
  eapply Nat.le_trans; [exact E|].
  eapply Nat.le_trans with (m:=encodingSize f*(encodingSize t+1+encodingSize t*encodingSize f)).
  - apply Nat.mul_le_mono_l; lia.
  - nia.
Qed.

Theorem walk_encoding n k (t u : Term nat n) : Steps k t u -> encodingSize u<=encodingSize t^(3^k).
Proof.
  intro H; induction H; [cbn [Nat.pow]; lia|].
  eapply Nat.le_trans; [exact IHSteps|].
  pose proof (Nat.pow_le_mono_l _ _ (3^k) (step_encoding _ _ _ H)) as E.
  rewrite <- Nat.pow_mul_r in E; change (encodingSize v^(3^k)<=encodingSize t^(3^(S k))) in E; exact E.
Qed.

Theorem execution_encoding p n (t u : Term nat n) : execute p t=Some u ->
  encodingSize u<=encodingSize t^(3^steps p).
Proof.
  intro E; destruct (execution_complete _ _ _ _ E) as [q Hq].
  pose proof (walk_encoding _ _ _ _ (standard_walk _ _ _ q)) as H; now rewrite Hq in H.
Qed.

Lemma powered_budget s v h c K : 1<=s -> v<=s^(3^h) -> h+c<=K -> v^(3^c)<=s^(3^K).
Proof.
  intros HS HV HK; eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HV|].
  rewrite <- Nat.pow_mul_r,<-Nat.pow_add_r; apply Nat.pow_le_mono_r; [lia|].
  apply Nat.pow_le_mono_r; lia.
Qed.

End StandardWitnessBounds.
Print Assumptions StandardWitnessBounds.head_walk.
Print Assumptions StandardWitnessBounds.binary_walk.
Print Assumptions StandardWitnessBounds.standard_walk.
Print Assumptions StandardWitnessBounds.walk_nodes.
Print Assumptions StandardWitnessBounds.standard_nodes.
Print Assumptions StandardWitnessBounds.witness_bound.
Print Assumptions StandardWitnessBounds.walk_nodes_mono.
Print Assumptions StandardWitnessBounds.witnessed_execution_bound.
Print Assumptions StandardWitnessBounds.step_encoding.
Print Assumptions StandardWitnessBounds.walk_encoding.
Print Assumptions StandardWitnessBounds.execution_encoding.
Print Assumptions StandardWitnessBounds.powered_budget.
