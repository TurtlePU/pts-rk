(** Soundness for an individual frozen HFinite proof.  Only its actual numeral
    axiom lines need witnesses.  Intermediate formulas remain open and Gen is
    interpreted at every valuation, exactly as in the original checker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories ProofCode
  EARelationalSemantics HRelationalSemantics.
Import ListNotations.
Unset Implicit Arguments.

Lemma hr_hfinite_term_language t : term_wf THFinite t = term_wf TH t.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.
Lemma hr_hfinite_formula_language p : formula_wf THFinite p = formula_wf TH p.
Proof. induction p; cbn; now rewrite ?hr_hfinite_term_language, ?IHp, ?IHp1, ?IHp2. Qed.

Lemma hr_hfinite_raw_agreement tag :
  (forall n, tag <> HNumeral n) -> raw_axiom THFinite tag = raw_axiom TH tag.
Proof. intro H. destruct tag; try reflexivity. exfalso. exact (H index eq_refl). Qed.

Lemma hr_hfinite_axiom_agreement tag : (forall n, tag <> HNumeral n) ->
  axiom_formula THFinite tag = axiom_formula TH tag.
Proof.
  intro H. unfold axiom_formula. rewrite (hr_hfinite_raw_agreement tag H).
  destruct (raw_axiom TH tag) as [p|]; [now rewrite hr_hfinite_formula_language|reflexivity].
Qed.

Theorem hr_hfinite_axiom_cases tag p : axiom_formula THFinite tag = Some p ->
  axiom_formula TH tag = Some p \/ exists n, tag = HNumeral n /\ p = Ex (numeral n).
Proof.
  destruct tag; intro H;
    try solve [left; rewrite <- hr_hfinite_axiom_agreement;
      [exact H|intros n E; discriminate]].
  right. eexists. split; [reflexivity|].
  apply numeral_guard in H as [_ ->]. reflexivity.
Qed.

Definition hr_valid M p := forall rho, er_formula_denote M rho p.

Lemma hr_check_line M T previous l : Forall (hr_valid M) previous ->
  (forall tag, reason l = Ax tag -> axiom_formula T tag = Some (claim l) -> hr_valid M (claim l)) ->
  check_line (axiom_formula T) previous l = true -> hr_valid M (claim l).
Proof.
  intros Hprev Hax. destruct l as [c why]. destruct why as [a|i j|i]; cbn in *.
  - destruct (axiom_formula T a) as [p|] eqn:E; [|discriminate].
    intro H. apply formula_eqb_eq in H. subst c. exact (Hax a eq_refl E).
  - destruct (nth_error previous i) as [f|] eqn:Ei; [|discriminate].
    destruct f; try discriminate. destruct (nth_error previous j) as [p|] eqn:Ej; [|discriminate].
    intro H. apply andb_true_iff in H as [Hp Hq].
    apply formula_eqb_eq in Hp. apply formula_eqb_eq in Hq. subst p c.
    pose proof (@forall_nth_error formula (hr_valid M) previous i (Imp f1 f2) Hprev Ei) as Himp.
    pose proof (@forall_nth_error formula (hr_valid M) previous j f1 Hprev Ej) as Hante.
    intro rho. exact (Himp rho (Hante rho)).
  - destruct (nth_error previous i) as [p|] eqn:E; [|discriminate].
    intro H. apply formula_eqb_eq in H. subst c.
    pose proof (@forall_nth_error formula (hr_valid M) previous i p Hprev E) as Hp.
    intros rho x. apply Hp.
Qed.

Theorem hr_check_lines M T previous d : Forall (hr_valid M) previous ->
  (forall l tag, In l d -> reason l = Ax tag ->
    axiom_formula T tag = Some (claim l) -> hr_valid M (claim l)) ->
  check_lines (axiom_formula T) previous d = true -> Forall (hr_valid M) (map claim d).
Proof.
  revert previous. induction d as [|l d IH]; intros previous Hprev Hax Hcheck; [constructor|].
  cbn [check_lines] in Hcheck. apply andb_true_iff in Hcheck as [Hl Hd].
  assert (Hv : hr_valid M (claim l)).
  { apply (hr_check_line M T previous l Hprev); [intros tag; apply Hax; now left|exact Hl]. }
  constructor; [exact Hv|]. apply (IH (previous ++ [claim l])); [| |exact Hd].
  - apply Forall_app. split; [exact Hprev|]. constructor; [exact Hv|constructor].
  - intros a tag Ha. apply Hax. now right.
Qed.

Theorem hr_check_proof M T d p :
  (forall l tag, In l d -> reason l = Ax tag ->
    axiom_formula T tag = Some (claim l) -> hr_valid M (claim l)) ->
  check_proof T d p = true -> hr_valid M p.
Proof.
  intros Hax Hcheck.
  pose proof (hr_check_lines M T [] d (Forall_nil _) Hax
    (check_valid (axiom_formula T) d p Hcheck)) as Hv.
  pose proof (check_last (axiom_formula T) d p Hcheck) as Hlast.
  exact (@forall_nth_error formula (hr_valid M) (map claim d) (length d - 1) p Hv Hlast).
Qed.

Theorem hr_finite_checked_sound M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) d p :
  (forall l n, In l d -> reason l = Ax (HNumeral n) -> hr_valid M (Ex (numeral n))) ->
  check_proof THFinite d p = true -> hr_valid M p.
Proof.
  intros Hnum. apply (hr_check_proof M THFinite d p).
  intros l tag Hl Hwhy Hax. destruct (hr_hfinite_axiom_cases tag (claim l) Hax)
    as [Hbase|[n [-> E]]].
  - exact (hr_axiom_sound M classic HM tag (claim l) Hbase).
  - rewrite E. exact (Hnum l n Hl Hwhy).
Qed.

Theorem hr_contradiction_false M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho : ~ er_formula_denote M rho contradiction.
Proof.
  intro H. apply (proj1 (er_ex_denote M classic rho _)) in H as [x Hx].
  exact (Hx (er_eq_reflexive M A (er_extend M x rho) (Var 0))).
Qed.

Theorem hr_finite_contradiction_rejected M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) d :
  (forall l n, In l d -> reason l = Ax (HNumeral n) -> hr_valid M (Ex (numeral n))) ->
  check_proof THFinite d contradiction = false.
Proof.
  intro Hnum. destruct (check_proof THFinite d contradiction) eqn:H; [|reflexivity].
  exfalso. exact (hr_contradiction_false M classic (hr_algebra M HM) (fun _ => er_default M)
    (hr_finite_checked_sound M classic HM d contradiction Hnum H (fun _ => er_default M))).
Qed.

Print Assumptions hr_hfinite_axiom_cases.
Print Assumptions hr_check_proof.
Print Assumptions hr_finite_checked_sound.
Print Assumptions hr_finite_contradiction_rejected.
