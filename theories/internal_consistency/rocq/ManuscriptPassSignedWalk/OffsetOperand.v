(** Use one original raw-substitution service for all replacements below
    binders. The current replacement is the original offset-shift image
    at distance d. A physical parent Shift determines its successor. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax
 ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionNodes ArithmeticRawSubstitutionTotality
 ArithmeticOffsetShiftTotality ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftBridge
 ArithmeticShiftFunctionality ArithmeticModelCarrier ArithmeticFactTransport ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup
 ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term.
Definition state P n d u:=And (Le d n) (And (scoped P n u) (renamed P d u)).
Lemma state_ren P n d u f : rename_formula f (state P n d u)=state (rename_parameters f P) (rn f n) (rn f d) (rn f u).
Proof. unfold state;cbn [rename_formula];rewrite scoped_rename,renamed_rename;reflexivity. Qed.
Lemma state_sub P n d u f : subst_formula f (state P n d u)=state (subst_parameters f P) (subst_term f n) (subst_term f d) (subst_term f u).
Proof. unfold state;cbn [subst_formula];rewrite scoped_subst,renamed_subst;reflexivity. Qed.
Lemma initial G P (m:derives G (conditions P)) : derives G (state P (replacement_context P) Zero (replacement P)).
Proof.
 apply and_intro;[apply zero|apply and_intro].
 - eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticRawSubstitutionCarrier.source_to_scope G P m)|
   exact (source_model _ _ m)|exact (scope_model _ _ m)|exact (replacement_scope _ _ m)].
 - exact (ArithmeticOffsetShiftBridge.zero_fact G (coherence P) (source_bound P) (source_table P) (replacement_context P)
   Zero (replacement P) (coherence_conditions _ _ m) (source_model _ _ m) (offset_capacity _ _ m) (zero _ _) (replacement_scope _ _ m)).
Qed.

Theorem enter G P n d u w (m:derives G (conditions P)) (fit:derives G (Le (Succ n) (source_bound P)))
 (s:derives G (state P n d u)) (step:derives G (fact (target_table P) (Succ (target_bound P)) Shift [Zero;u;w])) :
 derives G (state P (Succ n) (Succ d) w).
Proof.
 pose (cost:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ s)) fit).
 pose (next:=ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source_table P) (offset_bound P) (offset_syntax P)
  (offset_table P) (Succ d) (replacement_context P) Zero (replacement P) (source_model _ _ m)
  (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (coherence_conditions _ _ m))
  (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (coherence_conditions _ _ m)) (offset_capacity _ _ m)
  cost (zero _ _) (replacement_scope _ _ m)).
 eapply ex_elim;[exact next|].
 match goal with |-derives (?F::?I) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
  pose (physical:=and_right _ _ _ (and_right _ _ _ (here I F))) end.
 pose proof (mv _ s) as old;rewrite state_ren in old.
 pose proof (mv _ m) as m';rewrite conditions_rename in m'.
 pose proof (mv _ step) as actual;rewrite fact_rename in actual.
 set (P':=rename_parameters S P) in *.
 pose (prior:=and_right _ _ _ (and_right _ _ _ old)).
 pose (succ_shift:=ArithmeticRawSubstitutionNodes.target_shift _ P' (rn S d) (rn S u) (Var 0) m' prior physical).
 pose (eq:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (target_model _ _ m') succ_shift actual).
 pose (scope:=ArithmeticRawSubstitutionNodes.successor_scope _ P' (rn S n) (rn S d) (rn S u) (Var 0) m'
   (mv _ fit) (and_left _ _ _ (and_right _ _ _ old)) prior physical).
 unfold shift_formula;rewrite state_ren;apply and_intro;[apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;
   exact (and_left _ _ _ old)|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact scope];exact (eq_reflexivity _ _,(eq,tt)).
 - eapply ArithmeticFactTransport.transport;[|exact physical];exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.

Theorem at_offset G P n k d u t Z (m:derives G (conditions P)) (cut:derives G (Le k n)) (s:derives G (state P n d u))
 (input:derives G (source P n t))
 (use:forall J f x,TypingViews.moves G J f -> derives J (Le x (rn f (target_bound P))) ->
  derives J (output (rename_parameters f P) (rn f k) (rn f u) (rn f t) x) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (rest:=and_right _ _ _ s).
 pose (ready:=ArithmeticRawSubstitutionTotality.at_offset G P t n k d u m cut (and_left _ _ _ s) input
   (and_left _ _ _ rest) (and_right _ _ _ rest)).
 eapply ex_elim;[exact ready|].
 match goal with |-derives (?F::?I) _=>pose (row:=and_right _ _ _ (and_right _ _ _ (here I F)));
 exact (use _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G F)
   (ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 row)) row) end.
Qed.
Print Assumptions initial.
Print Assumptions enter.
Print Assumptions at_offset.
