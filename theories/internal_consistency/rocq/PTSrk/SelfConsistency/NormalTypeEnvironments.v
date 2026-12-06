(** Typed environments for hereditary substitution of normal forms. These
    are auxiliary hypotheses for substitution, not an added source premise.
    The single-variable environment and binder extension are constructed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadbackWorkers
  NormalFormAlgebra NormalFormRenaming NormalizedTypeJudgments
  NormalizedTypeRenaming.

Module NormalTypeEnvironments.
Import PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalFormRenaming.NormalFormRenaming
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeRenaming.NormalizedTypeRenaming.

Lemma apply_neutral r n (f u : Term nat n) :
  isLambda f=false -> apply_nf r n f u=Some (app f u).
Proof. destruct r; destruct f; cbn [apply_nf form_workers base_form app_form];
  intro E; try discriminate; reflexivity. Qed.

Lemma replace_variables r k (t : Term nat k) : normalb t=true ->
  forall n (rho : Fin k -> Fin n),
  replace_nf r t (fun i=>var (rho i))=Some (rename rho t).
Proof.
  unfold replace_nf; induction t; intro H; intros dest rho; cbn [replace_form rename]; try reflexivity.
  - apply andb_true_iff in H as [HA HB].
    rewrite (IHt1 HA).
    assert (E : replace_nf r t2 (transpose (fun i=>var (rho i)))=
      replace_nf r t2 (fun i=>var (weak rho i))).
    { apply replace_form_ext; intro i; dependent elimination i; reflexivity. }
    change (match replace_nf r t2 (transpose (fun i=>var (rho i))) with
      Some B=>Some (Π (rename rho t1) B) | None=>None end=
      Some (Π (rename rho t1) (rename (weak rho) t2))).
    rewrite E; unfold replace_nf; rewrite (IHt2 HB); reflexivity.
  - apply andb_true_iff in H as [HA HB].
    rewrite (IHt1 HA).
    assert (E : replace_nf r t2 (transpose (fun i=>var (rho i)))=
      replace_nf r t2 (fun i=>var (weak rho i))).
    { apply replace_form_ext; intro i; dependent elimination i; reflexivity. }
    change (match replace_nf r t2 (transpose (fun i=>var (rho i))) with
      Some B=>Some (lam (rename rho t1) B) | None=>None end=
      Some (lam (rename rho t1) (rename (weak rho) t2))).
    rewrite E; unfold replace_nf; rewrite (IHt2 HB); reflexivity.
  - change (normalb t1 && normalb t2 && negb (isLambda t1)=true) in H.
    repeat rewrite andb_true_iff in H; destruct H as [[HF HU] HN].
    apply negb_true_iff in HN.
    rewrite (IHt1 HF),(IHt2 HU); apply apply_neutral.
    destruct t1; cbn [isLambda rename] in *; auto.
Qed.

Lemma replace_identity r n (t : Term nat n) :
  normalb t=true -> replace_nf r t (@var nat n)=Some t.
Proof.
  intro H; pose proof (replace_variables r n t H n (fun i=>i)) as E.
  rewrite rename_id in E; exact E.
Qed.

Lemma replace_shift_single r n (t u : Term nat n) : normalb t=true ->
  replace_nf r (shift t) (@push nat 0 n u)=Some t.
Proof. unfold shift,replace_nf; rewrite replace_form_input; apply replace_identity. Qed.

Lemma replace_shift_lift r k n (t : Term nat k) (sigma : Fin k -> Term nat n) :
  replace_nf r (shift t) (transpose sigma)=option_map shift (replace_nf r t sigma).
Proof.
  unfold shift at 1; unfold replace_nf at 1; rewrite replace_form_input.
  change (replace_nf r t (fun i=>rename fsucc (sigma i))=
    option_map shift (replace_nf r t sigma)).
  apply replace_nf_output.
Qed.

Definition Classified r {n} (G : Ctx nat n) T : Prop :=
  exists a, a<=r /\ inhabited (typ G T (𝓤 a)).

Record Environment r {k n} (G : Ctx nat k) (D : Ctx nat n)
  (sigma : Fin k -> Term nat n) : Prop := {
  environment_normal : forall i,normalb (sigma i)=true;
  environment_typed : forall i,exists T,
    replace_nf r (G !! i) sigma=Some T /\ inhabited (typ D (sigma i) T);
  environment_lambda : forall i,isLambda (sigma i)=true -> Classified r G (G !! i)
}.

Lemma lifted_environment r k n (G : Ctx nat k) (D : Ctx nat n) sigma A A' a :
  Environment r G D sigma -> typ G A (𝓤 a) -> normalb A=true ->
  replace_nf r A sigma=Some A' -> typ D A' (𝓤 a) ->
  Environment r (G & A) (D & A') (transpose sigma).
Proof.
  intros [HN HT HL] PA HA EA PA'.
  pose proof (replacement_normal _ _ _ _ _ _ HA HN EA) as HA'.
  constructor.
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [transpose fin_match];
      [reflexivity|apply normal_rename,HN].
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [index].
    + exists (shift A'); split.
      * change (replace_nf r (shift A) (transpose sigma)=Some (shift A')).
        rewrite replace_shift_lift,EA; reflexivity.
      * constructor; exact (typ_variable (D & A') fzero (wf_extend D A' a PA' HA')).
    + destruct (HT i) as [T [ET [PT]]]; exists (shift T); split.
      * change (replace_nf r (shift (G !! i)) (transpose sigma)=Some (shift T)).
        rewrite replace_shift_lift,ET; reflexivity.
      * constructor; exact (weakened _ _ _ _ PT _ _ PA' HA').
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [transpose fin_match isLambda];
      [discriminate|].
    intro E; change (isLambda (shift (sigma i))=true) in E.
    assert (EL : isLambda (sigma i)=true).
    { destruct (sigma i); exact E. }
    destruct (HL i EL) as [b [Hb [PB]]].
    exists b; split; [exact Hb|constructor; exact (weakened _ _ _ _ PB _ _ PA HA)].
Qed.

Lemma single_environment r n (D : Ctx nat n) A u a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> normalb u=true -> a<=r ->
  Environment r (D & A) D (@push nat 0 n u).
Proof.
  intros PA HA PU HU Har; constructor.
  - intro i; dependent elimination i; [exact HU|reflexivity].
  - intro i; dependent elimination i as [fzero|fsucc i]; cbn [index].
    + exists A; split; [apply replace_shift_single,HA|constructor; exact PU].
    + exists (D !! i); split.
      * apply replace_shift_single; exact (proj1 (proj2 judgment_normality _ _ _ _ PU) i).
      * constructor; exact (typ_variable D i (NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ PU)).
  - intro i; dependent elimination i as [fzero|fsucc i]; [|discriminate].
    intro E; exists a; split; [exact Har|constructor; exact (weakened _ _ _ _ PA _ _ PA HA)].
Qed.

End NormalTypeEnvironments.
Print Assumptions NormalTypeEnvironments.replace_variables.
Print Assumptions NormalTypeEnvironments.replace_identity.
Print Assumptions NormalTypeEnvironments.replace_shift_single.
Print Assumptions NormalTypeEnvironments.replace_shift_lift.
Print Assumptions NormalTypeEnvironments.lifted_environment.
Print Assumptions NormalTypeEnvironments.single_environment.
