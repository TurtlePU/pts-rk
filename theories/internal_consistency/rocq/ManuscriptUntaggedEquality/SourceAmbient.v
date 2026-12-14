(** Fixed services and the first funded source digit. They are shared by
    the entire original proof-code induction, including sibling subtrees. *)
From ManuscriptUntaggedEquality Require Import Occurrence Sites.
From ManuscriptUntaggedEquality Require PriorOccurrence Midpoint ProductSites.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptSourceCoherence Require Untagged UntaggedRows.
From ManuscriptPassSize Require RankWindow SourceSlots.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticDomainSyntax
 ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticLeastModelSubstitution ArithmeticTypedSourceTreeViews
 ArithmeticTowerRowSyntax ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticSubstitutionComposition.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st := subst_term.
Local Abbreviation mapped := RoundLogic.mapped.
Definition initial (e:nat -> term) := ArithmeticBoundedDigits.digitF (e 14)(e 13) (position e Zero) (e 17).
Definition room (e:nat -> term) := And (Le (Midpoint.fee(e 0))(e 3)) (And (Le (Midpoint.fee(e 0))(e 5))
 (And (Le (e 3)(e 17)) (And (Le (e 4)(e 17)) (Le (e 5)(e 17))))).
Definition data e := And (PriorOccurrence.frame e) (And (ProductSites.ready(sites e)) (And (initial e) (room e))).
Definition assumptions := data Var.
Lemma frame_sub e s : subst_formula s (PriorOccurrence.frame e) = PriorOccurrence.frame (mapped(st s)e).
Proof. unfold PriorOccurrence.frame,RankWindow.input,RankWindow.fields;cbn [subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticTypedSourceTreeViews.root_point_subst,
 ArithmeticTowerRowSyntax.segment_subst,ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity. Qed.
Lemma ready_sub e s : subst_formula s (ProductSites.ready(sites e)) = ProductSites.ready(sites(mapped(st s)e)).
Proof.
 unfold ProductSites.ready,tables,TypingProgram.model;cbn [subst_formula];rewrite Untagged.model_sub,
 ArithmeticHornModelSubstitution.original_model_subst,ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst. unfold Workspace.price,AgreementScope.scope_width.
 rewrite ArithmeticTermTowerBounds.iterate_subst,ArithmeticCallSyntax.numeral_subst.
 unfold sites,mapped;cbn [List.nth];rewrite UntaggedRows.width_sub;reflexivity.
Qed.
Lemma data_sub e s : subst_formula s (data e) = data (mapped(st s)e).
Proof. unfold data,initial,room;cbn [subst_formula];rewrite frame_sub,ready_sub,
 ArithmeticBoundedDigitSubstitution.bounded_digit_subst,Occurrence.pos_sub.
 unfold Midpoint.fee;rewrite Window.width_sub,UntaggedRows.width_sub;reflexivity. Qed.
Lemma apply_data e : subst_formula e assumptions = data e.
Proof. apply data_sub. Qed.
Lemma data_ren e f : rename_formula f (data e) = data (act f e).
Proof.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,data_sub.
 unfold data,PriorOccurrence.frame,initial,room,position,sites,mapped,act.
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity.
Qed.
