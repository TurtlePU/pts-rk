(** Normalization of displayed H formulas by their proved denotation laws.
    Each caller supplies only its own atomic relations.  The normalizer
    does not unfold formula templates, search for facts, or discharge a
    language, scope, definability, or model obligation. *)
From Stdlib Require Import Lists.List.
From Hw Require Import HSetoidSemantics HSetoidFacts HSetoidScopedSemantics.

Ltac hss_denote_with M classic atoms :=
  repeat first [progress atoms
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite (hss_denote_iff M classic)
    |progress setoid_rewrite hss_denote_imp
    |progress setoid_rewrite hss_denote_all
    |progress setoid_rewrite hss_denote_mem
    |progress setoid_rewrite hss_denote_eq];
  cbn [hs_term_denote hs_extend hs_slots nth].
