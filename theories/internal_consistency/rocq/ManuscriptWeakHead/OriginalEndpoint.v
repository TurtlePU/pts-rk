(** Forget only the two product labels. Every recovered active edge is an
    original beta step, and the fresh probe uses the original head evaluator. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import AbstractRewriting Reduction.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation HereditaryEvaluation.

Fixpoint forget {n} (s : expr n) : Term nat n :=
  match s with
  | sort i => 𝓤 i
  | variable i => var i
  | product _ _ A B => Π (forget A) (forget B)
  | abstraction A b => lam (forget A) (forget b)
  | application f u => app (forget f) (forget u)
  end.

Lemma forget_ren m (s : expr m) : forall n (f : Fin m -> Fin n),
  forget (ren f s) = rename f (forget s).
Proof. induction s; intros; simpl; f_equal; auto. Qed.

Lemma forget_sub m (s : expr m) : forall n (f : Fin m -> expr n),
  forget (sub f s) = replace (fun i => forget (f i)) (forget s).
Proof.
  induction s; intros; simpl; rewrite ?IHs1, ?IHs2; f_equal;
    apply replace_ext; intro i; dependent elimination i; simpl; auto using forget_ren.
Qed.

Lemma forget_single n (s : expr (S n)) u :
  forget (single s u) = subst (forget s) (forget u).
Proof.
  unfold single, subst; rewrite forget_sub; apply replace_ext;
    intro i; dependent elimination i; reflexivity.
Qed.

Lemma original_step n (s t : expr n) :
  position_step s t -> step nat n (forget s) (forget t).
Proof.
  intro P; induction P; simpl; rewrite ?forget_single; constructor; assumption.
Qed.

Lemma original_path n (s t : expr n) : path s t -> forget s ↠ᵝ forget t.
Proof. intro P; induction P; [reflexivity|etransitivity; [exact IHP|apply rtc_in, original_step; assumption]]. Qed.

Lemma original_head n (s : expr n) :
  RkEval.head_step (forget s) = option_map forget (head_step s).
Proof.
  induction s; try reflexivity.
  destruct s1; try reflexivity.
  - simpl; now rewrite forget_single.
  - change (option_map (fun h => app h (forget s2))
              (RkEval.head_step (forget (application s1_1 s1_2))) =
            option_map forget (option_map (fun h => application h s2) (head_step (application s1_1 s1_2)))).
    rewrite IHs1; destruct (head_step (application s1_1 s1_2)); reflexivity.
Qed.

Theorem weak_head_reduct n (G : telescope n) s T g (D : judgment G s T g) :
  exists v, forget s ↠ᵝ forget v /\ RkEval.head_step (forget v) = None /\
            inhabited (judgment G v T g).
Proof.
  destruct (normalize _ _ _ _ _ D) as [v [P N]]. exists v; split.
  - apply original_path, P.
  - split; [rewrite original_head, (normal_stops _ _ N); reflexivity|].
    exact (inhabits (replay _ _ _ P _ _ _ D)).
Qed.

Lemma original_bottom : forget bottom = NativeProofCodes.Bottom.
Proof. reflexivity. Qed.

Print Assumptions original_bottom.
Print Assumptions weak_head_reduct.
Print Assumptions change_context.
Print Assumptions product_fields.
Print Assumptions sort_not_variable.
