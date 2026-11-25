(** External existence of typed normal reducts in the ORIGINAL rank PTS.
    This uses its established strong normalization; it constructs no internal
    normalization program and assumes no canonicity or Bottom separation. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction
  AbstractRewriting SN.
From PTSrk.NormalizationComplexity Require Import Greedy.
From Interpretation_of_R Require Import DirectREval.

Module LowValidityNormalForms.

Lemma normal_step_none_normalb {n} (t : Term nat n) :
  RkEval.normal_step t = None -> normalb t = true.
Proof.
  induction t; intro H; cbn [RkEval.normal_step] in H;
    cbn [normalb]; try reflexivity.
  - destruct (RkEval.normal_step t1) eqn:E1; try discriminate.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in H; try discriminate.
    rewrite (IHt1 eq_refl), (IHt2 eq_refl); reflexivity.
  - destruct (RkEval.normal_step t1) eqn:E1; try discriminate.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in H; try discriminate.
    rewrite (IHt1 eq_refl), (IHt2 eq_refl); reflexivity.
  - assert (HL : isLambda t1 = false).
    { destruct t1; cbn [isLambda]; try reflexivity; discriminate H. }
    assert (E : (match RkEval.normal_step t1 with
      | Some f => Some (app f t2)
      | None => option_map (app t1) (RkEval.normal_step t2)
      end) = None).
    { destruct t1; try exact H; discriminate H. }
    destruct (RkEval.normal_step t1) eqn:E1; try discriminate E.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in E; try discriminate.
    rewrite (IHt1 eq_refl), (IHt2 eq_refl), HL; reflexivity.
Qed.

Lemma sn_normal_reduct {n} (t : Term nat n) :
  SN.sn t -> exists u, reduces_to nat n t u /\ normalb u = true.
Proof.
  intro H; induction H as [t Hnext IH].
  destruct (RkEval.normal_step t) as [v|] eqn:E.
  - pose proof (RkEval.normal_step_sound t v E) as Hstep.
    destruct (IH v Hstep) as [u [Hred Hnormal]].
    exists u; split; [eapply rtc_step; eassumption | exact Hnormal].
  - exists t; split; [constructor | now apply normal_step_none_normalb].
Qed.

Theorem typed_normal_reduct {n} (G : Ctx nat n) (t T : Term nat n) :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T ->
  exists u, reduces_to nat n t u /\ normalb u = true /\
    @typ nat RankSorts n G u T.
Proof.
  intros HG Ht.
  destruct (sn_normal_reduct t (Ranks.strong_normalization G t T HG Ht))
    as [u [Hred Hnormal]].
  exists u; split; [exact Hred | split; [exact Hnormal |]].
  eapply Preservation.subject_reduction'; eassumption.
Qed.

Theorem typed_normal_form {n} (G : Ctx nat n) (t T : Term nat n) :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T ->
  exists u, normalb u = true /\ @typ nat RankSorts n G u T.
Proof.
  intros HG Ht; destruct (typed_normal_reduct G t T HG Ht)
    as [u [_ Hu]]; now exists u.
Qed.

End LowValidityNormalForms.
Print Assumptions LowValidityNormalForms.typed_normal_reduct.
Print Assumptions LowValidityNormalForms.typed_normal_form.
