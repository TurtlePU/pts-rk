(** One ordinary offset/substitution family covers every uniform rank row
    and the history's actual scope observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticSelectedStampPrefixSupply ArithmeticUniformStampObservers ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepFamily.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation source:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation table:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Definition ready (p:fs) P:=And (cond P) (And (Le (rank p) (source P)) (Le (p 1) (source P))).
Lemma ready_ren p P f:rename_formula f (ready p P)=ready (ren f p) (rp f P).
Proof. unfold ready;cbn [rename_formula];rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Theorem allocate G p X (go:forall K f P,ext G K f->derives K (ready (ren f p) P)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.offset G (Add (rank p) (p 1)) Zero X);intros K f F m room amount models;eapply (go K f (ArithmeticTypingOffsetParameters.substitutions F) m).
 pose proof (ArithmeticTypingOffsetModels.source_input_bound K F models) as fit;rewrite room in fit;cbn [rename_term] in fit;rewrite ArithmeticUniformStampObservers.rank_ren in fit.
 apply and_intro;[exact (ArithmeticTypingOffsetModels.substitution_conditions K F models)|apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fit]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fit]]].
Qed.
Definition argument G p P n a (F:derives G (ready p P)) (O:derives G (ArithmeticUniformStampObservers.models p)) (SC:derives G (ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [n;a])):derives G (ArithmeticCheckerFacts.fact (table P) (Succ(source P)) Scope [n;a]).
Proof. eapply (ArithmeticModelCarrier.original_fact G (p 1) (source P) (p 3) (table P));[do 2 eapply and_right;exact F|eapply and_left;exact O|apply ArithmeticOffsetSubstitutionSetup.source_model;eapply and_left;exact F|exact SC]. Qed.
End ArithmeticUniformSweepFamily.
Print Assumptions ArithmeticUniformSweepFamily.allocate.
