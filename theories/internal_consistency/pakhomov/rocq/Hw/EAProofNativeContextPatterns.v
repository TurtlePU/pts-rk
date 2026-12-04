(** Finite H contexts applied to arbitrary native code holes.  Only the
    finite context is traversed externally; hole codes remain model values. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EAAckermannBits
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateDirectAxioms
  EAProofNativeSyntaxFork EAProofNativeSyntaxPatterns EAProofNativeSyntaxShapes EAProofNativeSyntaxTyping.
Import ListNotations.
Unset Implicit Arguments.

Inductive eac_h_pattern (kind : nat -> bool) : bool -> eap_pattern -> Prop :=
| EAC_Hole i : eac_h_pattern kind (kind i) (EAPCode i)
| EAC_Vh p : eac_h_pattern kind true p -> eac_h_pattern kind true (eap_pat_vh p)
| EAC_Eq p q : eac_h_pattern kind true p -> eac_h_pattern kind true q ->
    eac_h_pattern kind false (eap_pat_eq p q)
| EAC_Mem p q : eac_h_pattern kind true p -> eac_h_pattern kind true q ->
    eac_h_pattern kind false (eap_pat_mem p q)
| EAC_Imp p q : eac_h_pattern kind false p -> eac_h_pattern kind false q ->
    eac_h_pattern kind false (eap_pat_imp p q)
| EAC_Not p : eac_h_pattern kind false p -> eac_h_pattern kind false (eap_pat_not p)
| EAC_All p : eac_h_pattern kind false p -> eac_h_pattern kind false (eap_pat_all p).

Section Patterns.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_h_typed_proper term_root a b : er_equality M a b ->
  (eas_h_typed M term_root a <-> eas_h_typed M term_root b).
Proof.
  intro E. apply (er_formula_valuation_proper M A).
  intros [|i]; cbn [enc_values nth]; [exact E|apply er_eq_refl; exact A].
Qed.

Lemma eac_tagged_mono rho tags (P Q : er_carrier M -> Prop) c :
  (forall x, P x -> Q x) -> eas_tagged_values M rho tags P c -> eas_tagged_values M rho tags Q c.
Proof.
  intro H. revert c. induction tags as [|t tags IH]; intros c Hc; [exact (H c Hc)|].
  destruct Hc as [d [Hd HP]]. exists d. split; [exact Hd|now apply IH].
Qed.
Lemma eac_tagged_pick rho tags (P : er_carrier M -> Prop) c :
  eas_tagged_values M rho tags P c ->
  exists a, eas_tagged_values M rho tags (fun x => er_equality M x a) c /\ P a.
Proof.
  revert c. induction tags as [|t tags IH]; intros c H.
  - exists c. split; [apply er_eq_refl; exact A|exact H].
  - destruct H as [d [Hd HP]]. destruct (IH d HP) as [a [Ha HP']].
    exists a. split; [exists d; auto|exact HP'].
Qed.

Theorem eac_unary_parts tags p values numbers c :
  eas_pattern_values M (eas_tagged_pattern tags p) values numbers c ->
  exists a, eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) a c /\
    eas_pattern_values M p values numbers a.
Proof.
  intro H. pose (rho := enc_values M [c]).
  apply (proj1 (eas_pattern_values_tags M classic HM rho tags p values numbers c)) in H.
  destruct (eac_tagged_pick rho tags _ c H) as [a [Ha Hp]]. exists a. split; [|exact Hp].
  exact (proj2 (eas_unary_shape M classic HM rho tags a c) Ha).
Qed.

Theorem eac_binary_parts tags p q values numbers c :
  eas_pattern_values M (eas_tagged_pattern tags (EAPFork p q)) values numbers c ->
  exists a b, eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c /\
    eas_pattern_values M p values numbers a /\ eas_pattern_values M q values numbers b.
Proof.
  intro H. pose (rho := enc_values M [c]).
  apply (proj1 (eas_pattern_values_tags M classic HM rho tags (EAPFork p q) values numbers c)) in H.
  destruct (eac_tagged_pick rho tags _ c H) as [d [Hd [a [b [_ [_ [Hfork [Hp Hq]]]]]]]].
  exists a,b. split; [|auto]. apply (proj2 (eas_binary_shape M classic HM rho tags a b c)).
  apply (eac_tagged_mono rho tags (fun x => er_equality M x d) (eas_fork_values M a b) c); [|exact Hd].
  intros x E. exact (proj2 (eas_fork_values_proper M classic HM a b x a b d
    (er_eq_refl M A a) (er_eq_refl M A b) E) Hfork).
Qed.

Theorem eac_pattern_typed kind term_root p : eac_h_pattern kind term_root p ->
  forall values numbers c, (forall i, eas_h_typed M (kind i) (values i)) ->
    eas_pattern_values M p values numbers c -> eas_h_typed M term_root c.
Proof.
  intro H. induction H as [i|p Hp IHp|p q Hp IHp Hq IHq|p q Hp IHp Hq IHq|
    p q Hp IHp Hq IHq|p Hp IHp|p Hp IHp]; intros values numbers c Hholes H.
  - apply (proj2 (eas_h_typed_proper (kind i) c (values i) H)), Hholes.
  - destruct (eac_unary_parts [Atom 2;Atom 0] p values numbers c H) as [a [Hg Ha]].
    exact (eas_h_vh_typed M classic HM a c (IHp values numbers a Hholes Ha) Hg).
  - destruct (eac_binary_parts [Atom 0] p q values numbers c H) as [a [b [Hg [Ha Hb]]]].
    exact (eas_h_eq_typed M classic HM a b c (IHp values numbers a Hholes Ha)
      (IHq values numbers b Hholes Hb) Hg).
  - destruct (eac_binary_parts [Atom 2;Atom 0] p q values numbers c H) as [a [b [Hg [Ha Hb]]]].
    exact (eas_h_mem_typed M classic HM a b c (IHp values numbers a Hholes Ha)
      (IHq values numbers b Hholes Hb) Hg).
  - destruct (eac_binary_parts [Atom 4] p q values numbers c H) as [a [b [Hg [Ha Hb]]]].
    exact (eas_h_imp_typed M classic HM a b c (IHp values numbers a Hholes Ha)
      (IHq values numbers b Hholes Hb) Hg).
  - destruct (eac_unary_parts [Atom 5] p values numbers c H) as [a [Hg Ha]].
    exact (eas_h_not_typed M classic HM a c (IHp values numbers a Hholes Ha) Hg).
  - destruct (eac_unary_parts [Atom 6] p values numbers c H) as [a [Hg Ha]].
    exact (eas_h_all_typed M classic HM a c (IHp values numbers a Hholes Ha) Hg).
Qed.

End Patterns.

Theorem eac_prop_claim_typed k : eac_h_pattern (fun _ => false) false (eap_prop_claim_pattern k).
Proof.
  destruct k; cbn [eap_prop_claim_pattern]; repeat constructor;
    match goal with |- eac_h_pattern ?sort _ (EAPCode ?i) => exact (EAC_Hole sort i) end.
Qed.
Theorem eac_term_claim_typed k : eac_h_pattern (fun _ => true) false (eap_term_claim_pattern k).
Proof.
  destruct k; cbn [eap_term_claim_pattern]; unfold eap_pat_iff, eap_pat_and; repeat constructor;
    match goal with |- eac_h_pattern ?sort _ (EAPCode ?i) => exact (EAC_Hole sort i) end.
Qed.

Print Assumptions eac_pattern_typed.
Print Assumptions eac_prop_claim_typed.
Print Assumptions eac_term_claim_typed.
