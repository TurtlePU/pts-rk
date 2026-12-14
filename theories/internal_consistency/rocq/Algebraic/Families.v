(** Dispatch accepted HFinite axiom lines, retaining the actual language
    guards of each term. Logical realizations are required only on used lines. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert.
From LogicalReplay Require Logical.
From ModelQuery Require World.
From Algebraic Require Lines Numerals Domain Admission Separation.
Import FirstOrder FunctionalSyntax.
Module T := Hw.Theories.
Module H := Hw.Syntax.
Definition accept := T.axiom_formula T.THFinite.

Definition logical_lines w (cert:Hilbert.proof_data T.axiom_tag) :=
  forall tag p, In (Hilbert.Line p (Hilbert.Ax tag)) cert ->
    Logical.user tag=false -> accept tag=Some p -> Lines.valid w p.

Local Lemma term_language t : T.term_wf T.THFinite t=T.term_wf T.TH t.
Proof. induction t; cbn; congruence. Qed.

Local Lemma ext_inputs a b (ok:T.formula_wf T.THFinite (T.extensionality_formula a b)=true) :
    T.term_wf T.TH a=true /\ T.term_wf T.TH b=true.
Proof.
  cbn [T.extensionality_formula H.Iff H.And T.formula_wf] in ok.
  repeat rewrite andb_true_iff in ok. rewrite <-!term_language. tauto.
Qed.
Local Lemma sep_input a p (ok:T.formula_wf T.THFinite(T.separation_formula a p)=true):
    T.term_wf T.TH a=true.
Proof.
  cbn [T.separation_formula H.Ex H.Iff H.And T.formula_wf T.mem] in ok.
  repeat rewrite andb_true_iff in ok. rewrite T.term_wf_ren in ok. rewrite <-term_language. tauto.
Qed.
Local Lemma hierarchy_inputs a b (ok:T.formula_wf T.THFinite(T.hierarchy_formula a b)=true):
    T.term_wf T.TH a=true /\ T.term_wf T.TH b=true.
Proof.
  cbn [T.hierarchy_formula H.Iff H.And T.formula_wf T.mem T.vh T.term_wf] in ok.
  repeat rewrite andb_true_iff in ok. rewrite <-!term_language. tauto.
Qed.

Theorem used {n} G (b:term n) xs (chosen:Admission.report G b xs) cert
    (logic:logical_lines (Domain.world G xs) cert)
    (ext:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.extensionality_formula a b))
    (sep:forall a p, T.term_wf T.TH a=true ->
        Lines.valid (Domain.world G xs) (T.separation_formula a p))
    (hier:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.hierarchy_formula a b)) :
    Lines.used accept (Domain.world G xs) cert.
Proof.
  intros tag p inside accepted.
  destruct tag; try solve [apply (logic _ p inside eq_refl accepted)].
  all: unfold accept,T.axiom_formula in accepted;
    cbn [T.raw_axiom T.is_ea T.is_h T.is_hfinite andb T.guard] in accepted; try discriminate.
  all: apply T.guard_some in accepted as [wf <-].
  - destruct (ext_inputs _ _ wf); now apply ext.
  - apply sep. exact (sep_input _ _ wf).
  - destruct (hierarchy_inputs _ _ wf); now apply hier.
  - exact (Numerals.numeral G b xs _ chosen).
Qed.
Theorem nonlogical {n} G (b:term n) xs (chosen:Admission.report G b xs)
    (ext:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.extensionality_formula a b))
    (hier:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.hierarchy_formula a b))
    tag p (family:Logical.user tag=true) (ok:accept tag=Some p) :
    Lines.valid (Domain.world G xs) p.
Proof.
  pose (line:=@Hilbert.Line T.axiom_tag p (Hilbert.Ax tag)).
  refine (used G b xs chosen (line::nil) _ ext (Separation.valid G b xs chosen)
    hier tag p (or_introl eq_refl) ok).
  intros t q [same|[]] denied. unfold line in same; inversion same; subst. congruence.
Qed.

(** Per-tag form for the prefix publisher. The selected report supplies
    separation and every numeral. *)
Theorem at_tag {n} G (b:term n) xs (chosen:Admission.report G b xs)
    (logic:forall tag p, Logical.user tag=false -> accept tag=Some p ->
        Lines.valid (Domain.world G xs) p)
    (ext:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.extensionality_formula a b))
    (hier:forall a b, T.term_wf T.TH a=true -> T.term_wf T.TH b=true ->
        Lines.valid (Domain.world G xs) (T.hierarchy_formula a b))
    tag p (ok:accept tag=Some p) : Lines.valid (Domain.world G xs) p.
Proof.
  destruct (Logical.user tag) eqn:family.
  - exact (nonlogical G b xs chosen ext hier tag p family ok).
  - exact (logic tag p family ok).
Qed.
Print Assumptions used.
Print Assumptions nonlogical.
Print Assumptions at_tag.
