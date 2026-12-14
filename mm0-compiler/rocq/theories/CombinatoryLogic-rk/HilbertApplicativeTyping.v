From PTSrk Require Import Syntax Context Typing Ranks Inversions Reduction
  DefEq Preservation AbstractRewriting.
From PTSrk.Combinatory Require Import CatalogueHilbert ContextualHilbert
  HilbertApplicative HilbertRegularity CatalogueCompact.

(** Original typing is complete for the ACTUAL applicative grammar, up to
    conversion of its result type. The induction is on the supplied code,
    not on a desired Hilbert proof. Native type formation alone does not
    create an atom or a Hilbert inference rule.

    This bridge can consume a separately proved forward compiler. It does
    not assert that every original term has such a compiled representation. *)
Module HilbertApplicativeTyping.
Import ContextualHilbert HilbertApplicative.

Theorem native_convertible {n} {Gamma : Ctx nat n}
  (D : ContextDerivation Gamma) (c : Code n) A :
  @typ nat RankSorts n Gamma (expand c) A -> Convertible Gamma c A.
Proof.
  revert A. induction c as [i | r | l | f IHf x IHx]; intros A HT.
  - eapply convertible_type.
    + apply convertible_headed, headed_head, head_variable, D.
    + symmetry. exact (var_inversion RankSorts i A HT).
  - eapply convertible_type.
    + apply convertible_headed, headed_head, head_universe, D.
    + eapply uniqueness_of_typing.
      * exact (derivation_sound (context_universe D r)).
      * exact HT.
  - eapply convertible_type.
    + apply convertible_headed, headed_head, head_scheme, D.
    + eapply uniqueness_of_typing.
      * exact (derivation_sound (context_scheme D l)).
      * exact HT.
  - destruct (app_inversion RankSorts (expand f) (expand x) A HT)
      as [B [C [HF [HX HE]]]].
    eapply convertible_type.
    + exact (convertible_apply (IHf _ HF) (IHx _ HX)).
    + symmetry. exact HE.
Qed.

Theorem native_at_sort {n} {Gamma : Ctx nat n}
  (D : ContextDerivation Gamma) (c : Code n) r :
  @typ nat RankSorts n Gamma (expand c) (𝓤 r) ->
  Derives Gamma (expand c) (𝓤 r).
Proof.
  intro HT. destruct (convertible_sort (native_convertible D c _ HT)) as [hc].
  constructor. exact (headed_forget hc).
Qed.

(** A supplied H+ formation derivation permits the literal original result
    type, rather than only the forward common-reduct type. *)
Theorem native_exact {n} {Gamma : Ctx nat n}
  (D : ContextDerivation Gamma) (c : Code n) A r :
  @typ nat RankSorts n Gamma (expand c) A -> Derives Gamma A (𝓤 r) ->
  Derives Gamma (expand c) A.
Proof.
  intros HT [dA]. destruct (native_convertible D c A HT) as [B [[hc] HE]].
  constructor. exact (h_convert (headed_forget hc) dA HE).
Qed.

(** If both the subject and its classifier are actual applicative programs,
    no independent H+ premise is necessary beyond the context certificate. *)
Theorem native_applicative_judgment {n} {Gamma : Ctx nat n}
  (D : ContextDerivation Gamma) (c a : Code n) :
  @typ nat RankSorts n Gamma (expand c) (expand a) ->
  Derives Gamma (expand c) (expand a).
Proof.
  intro HT.
  pose (d0 := context_universe D 0).
  destruct (type_is_correct _ _ HT (derivation_wf d0)) as [r HA].
  exact (native_exact D c (expand a) r HT (native_at_sort D a r HA)).
Qed.

(** A forward program and a forward classifier program suffice to recover
    the exact annotated source judgment. Their native typings are checked
    inputs; neither existence nor compiler adequacy is silently assumed. *)
Theorem forward_programs {n} {Gamma : Ctx nat n}
  (D : ContextDerivation Gamma) (c a : Code n) M A r :
  @typ nat RankSorts n Gamma (expand c) A ->
  @typ nat RankSorts n Gamma (expand a) (𝓤 r) ->
  expand c ↠ᵝ M -> expand a ↠ᵝ A -> Derives Gamma M A.
Proof.
  intros HC HA HM HT.
  destruct (native_at_sort D a r HA) as [da].
  destruct (native_exact D c A r HC
    (inhabits (h_subject_reduction da HT))) as [dc].
  constructor. exact (h_subject_reduction dc HM).
Qed.

(** Exact criterion for the LITERAL compact Hilbert judgment.  Existence of
    these programs for every original judgment remains the completeness
    obligation; the criterion neither assumes nor silently supplies it. *)
Theorem compact_forward_programs_iff (M A : Term nat 0) :
  CatalogueCompact.Derives M A <->
  exists (c a : Code 0) r,
    @typ nat RankSorts 0 ε (expand c) A /\
    @typ nat RankSorts 0 ε (expand a) (𝓤 r) /\
    expand c ↠ᵝ M /\ expand a ↠ᵝ A.
Proof.
  rewrite CatalogueCompact.full_derives_iff, <- closed_iff.
  split.
  - intro H.
    destruct (HilbertRegularity.type_correct ε M A H) as [r HA].
    destruct (derives_extract ε M A H) as [c [HC HM]].
    destruct (derives_extract ε A (𝓤 r) HA) as [a [Ha Hr]].
    exists c, a, r. repeat split; try assumption;
      apply derives_sound; assumption.
  - intros [c [a [r [HC [HA [HM HT]]]]]].
    eapply forward_programs; [constructor | exact HC | exact HA | exact HM | exact HT].
Qed.

Print Assumptions native_convertible.
Print Assumptions native_at_sort.
Print Assumptions native_exact.
Print Assumptions native_applicative_judgment.
Print Assumptions forward_programs.
Print Assumptions compact_forward_programs_iff.

End HilbertApplicativeTyping.
