From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Import Reading.
From RankPrefix Require Bounded.
Import FirstOrder FunctionalSyntax ListNotations.
Module P := Hw.Hilbert.
Module T := Hw.Theories.

Definition missing := leaf (H.Eq (H.Var 0) (H.Var 0)).
Definition step (gs : list guard) (l : P.line T.axiom_tag) :=
 match P.reason l with
 | P.Ax _ => leaf (P.claim l)
 | P.MP i j => fork (nth i gs missing) (nth j gs missing)
 | P.Gen i => bind (nth i gs missing)
 end.
Definition append gs l := gs ++ [step gs l].
Definition conditions cert := nth (length cert - 1) (fold_left append cert []) missing.

Fixpoint genuine g : Prop :=
 match g with
 | leaf a => exists tag, T.axiom_formula T.TH tag = Some a
 | fork l r => genuine l /\ genuine r
 | bind l => genuine l
 end.
Definition supplies a g := genuine g /\ forall n G (top c b e : term n),
 derives G (test top c b e g) -> derives G (read top c b e a).
Lemma previous ps gs i a : Forall2 supplies ps gs ->
 nth_error ps i = Some a -> supplies a (nth i gs missing).
Proof. intro ok; revert i; induction ok; intros [|i] found; cbn in *;
 try discriminate; try congruence; auto. Qed.

Lemma advance ps gs l (past : Forall2 supplies ps gs) :
 P.check_line (T.axiom_formula T.TH) ps l = true -> supplies (P.claim l) (step gs l).
Proof.
 destruct l as [a [tag|i j|i]]; cbn [step P.check_line P.claim P.reason].
 - destruct (T.axiom_formula T.TH tag) as [q|] eqn:ok; try discriminate.
   intros eq; apply H.formula_eqb_eq in eq; subst; split; [now exists tag|auto].
 - destruct (nth_error ps i) as [arrow|] eqn:ai; try discriminate.
   destruct arrow; try discriminate. destruct (nth_error ps j) as [arg|] eqn:aj; try discriminate.
   intros ok; apply andb_true_iff in ok as [l r]; apply H.formula_eqb_eq in l,r; subst.
   destruct (previous _ _ _ _ past ai) as [gi di], (previous _ _ _ _ past aj) as [gj dj].
   split; [now split|]. intros n G top c b e both. eapply implication_elim;
   [apply di; exact (conjunction_left _ _ _ _ both)|apply dj; exact (conjunction_right _ _ _ _ both)].
 - destruct (nth_error ps i) as [body|] eqn:ai; try discriminate.
   intros eq; apply H.formula_eqb_eq in eq; subst. destruct (previous _ _ _ _ past ai) as [gi di].
   split; [exact gi|]. intros n G top c b e all. apply universal_intro,implication_intro,di.
   (* Specialize the inherited universal at the fresh variable. *)
   pose proof (under _ _ (less_equal (variable fzero) (raise top)) (Bounded.fresh_body G _ all)) as h.
   exact (implication_elim _ _ _ _ h (here_rule _ _)).
Qed.

Lemma history cert : forall ps gs, Forall2 supplies ps gs ->
 P.check_lines (T.axiom_formula T.TH) ps cert = true ->
 Forall2 supplies (ps ++ map P.claim cert) (fold_left append cert gs).
Proof. induction cert as [|l tail ih]; intros ps gs old ok; cbn in *.
 - now rewrite app_nil_r.
 - apply andb_true_iff in ok as [first rest]. replace (ps ++ P.claim l :: map P.claim tail)
     with ((ps ++ [P.claim l]) ++ map P.claim tail) by (rewrite <-app_assoc;reflexivity).
   apply ih; [apply Forall2_app; [exact old|constructor;[exact (advance _ _ _ old first)|constructor]]|exact rest].
Qed.

Theorem certified cert a (ok : T.check_proof T.TH cert a = true) : supplies a (conditions cert).
Proof. apply (previous _ _ _ _ (history cert [] [] (Forall2_nil _) (P.check_valid _ _ _ ok))).
 exact (P.check_last _ _ _ ok). Qed.

Theorem theoremhood cert a (ok : T.check_proof T.TH cert a = true) :
 @derives 0 [] (close (conditions cert) a).
Proof. apply universal_intro,universal_intro,universal_intro,implication_intro.
 apply (proj2 (certified _ _ ok)),here_rule. Qed.
Print Assumptions theoremhood.
