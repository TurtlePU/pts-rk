(** Derived Boolean context combinators, retaining the literal H encodings. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EAProofPredicateDirectAxioms EAProofNativeSyntaxTyping EAProofNativeContextTruth
  EACodedSatisfactionTables.
Unset Implicit Arguments.

Lemma eac_meaning_ext M cap stride truths fields numbers sort p P Q :
  eac_truth_meaning M cap stride truths fields numbers sort p P ->
  (forall a, P a <-> Q a) -> eac_truth_meaning M cap stride truths fields numbers sort p Q.
Proof.
  intros [Hp Hsem] E. split; [exact Hp|]. intros code Hcode Hpattern a Ha.
  rewrite (Hsem code Hcode Hpattern a Ha). apply E.
Qed.

Section Derived.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Variables cap D stride values truths length : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Variable sort : nat -> bool.
Hypothesis Htable : ecs_truth_table M cap D stride values length truths.
Hypothesis Hholes : forall i, eas_h_typed M (sort i) (fields i).

Theorem eac_meaning_and p q P Q : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort q Q ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_and p q) (fun a => P a /\ Q a).
Proof.
  intros Hp Hq. apply (eac_meaning_ext M cap stride truths fields numbers sort (eap_pat_and p q)
    (fun a => ~(P a -> ~Q a)) (fun a => P a /\ Q a)).
  - apply (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes).
    apply (eac_meaning_imp M classic HM cap D stride values truths length fields numbers sort Htable Hholes);
      [exact Hp|].
    exact (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes q Q Hq).
  - intro a. split; [intro H; split; apply classic; tauto|tauto].
Qed.
Theorem eac_meaning_iff p q P Q : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort q Q ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_iff p q) (fun a => P a <-> Q a).
Proof.
  intros Hp Hq. apply (eac_meaning_ext M cap stride truths fields numbers sort (eap_pat_iff p q)
    (fun a => (P a -> Q a) /\ (Q a -> P a)) (fun a => P a <-> Q a)); [|tauto].
  apply eac_meaning_and; apply (eac_meaning_imp M classic HM cap D stride values truths length fields numbers sort Htable Hholes);
    assumption.
Qed.
End Derived.
Print Assumptions eac_meaning_and.
Print Assumptions eac_meaning_iff.
