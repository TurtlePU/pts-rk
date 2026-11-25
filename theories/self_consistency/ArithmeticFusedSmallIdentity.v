(** Keep the elementary witness bound when exporting the actual scoped
    identity to a larger hereditary table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticHereditaryFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityModelSyntax
 ArithmeticVariableListBounds ArithmeticElementaryIdentityModels.
Module ArithmeticFusedSmallIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition packet B H W n:=BEx B (And (ArithmeticHereditaryFacts.fact (shift_term H) (Succ (shift_term W)) ArithmeticHereditaryProgram.Identity [shift_term n;Var 0])
 (ArithmeticHereditaryFacts.fact (shift_term H) (Succ (shift_term W)) ArithmeticHereditaryProgram.EnvScope [shift_term n;shift_term n;Var 0])).
Lemma packet_rename B H W n f:rename_formula f (packet B H W n)=packet (rename_term f B) (rename_term f H) (rename_term f W) (rename_term f n).
Proof. unfold packet,BEx;cbn [rename_formula rename_term];rewrite !ArithmeticHereditaryFacts.fact_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G B H W n I (BI:derives G (Le I B))
 (ID:derives G (ArithmeticHereditaryFacts.fact H (Succ W) ArithmeticHereditaryProgram.Identity [n;I]))
 (SC:derives G (ArithmeticHereditaryFacts.fact H (Succ W) ArithmeticHereditaryProgram.EnvScope [n;n;I])):derives G (packet B H W n).
Proof. apply (ex_intro _ _ I);cbn [inst subst_formula subst_term replace_zero];unfold ArithmeticHereditaryFacts.fact;rewrite !ArithmeticCheckerFacts.fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact BI|apply and_intro;assumption]. Defined.
Definition with_point G B R T S H W U n (P:derives G (ArithmeticIdentityModelSyntax.point B R T n))
 (M:derives G (ArithmeticCheckerFacts.model S U (Succ S))) (J:derives G (ArithmeticHereditaryFacts.model W U (Succ S) H (Succ W)))
 (BS:derives G (Le B S)) (BW:derives G (Le B W)):derives G (packet B H W n).
Proof.
 pose proof (renaming _ _ Datatypes.S P) as PP;rewrite ArithmeticIdentityModelSyntax.point_rename in PP.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticCheckerFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S J) as PJ;rewrite ArithmeticHereditaryFacts.model_rename in PJ.
 eapply ex_elim;[do 2 eapply and_right;exact P|];unfold shift_formula;rewrite packet_rename.
 eapply (introduce _ _ _ _ _ (Var 0));[eapply and_left;apply here| |].
 all: (
 eapply ArithmeticHereditaryCarrier.two_model_fact;[relax (renaming _ _ Datatypes.S BW)|relax (renaming _ _ Datatypes.S BS)|
 eapply and_left;relax PP|relax PM|eapply and_left;eapply and_right;relax PP|relax PJ|];
 first [eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here]).
Defined.
Definition bounded_identity G S U W H n (M:derives G (ArithmeticCheckerFacts.model S U (Succ S)))
 (J:derives G (ArithmeticHereditaryFacts.model W U (Succ S) H (Succ W)))
 (BS:derives G (Le (ArithmeticVariableListBounds.limit n) S)) (BW:derives G (Le (ArithmeticVariableListBounds.limit n) W)):
 derives G (packet (ArithmeticVariableListBounds.limit n) H W n).
Proof.
 pose (B:=ArithmeticVariableListBounds.limit n). pose (C:=ArithmeticFiniteSetActions.capacity (Succ B)).
 pose proof (push 2 C G _ M) as PM;unfold raise in PM;rewrite ArithmeticCheckerFacts.model_rename in PM.
 pose proof (push 2 C G _ J) as PJ;unfold raise in PJ;rewrite ArithmeticHereditaryFacts.model_rename in PJ.
 eapply (eliminate 2 C);[|exact (ArithmeticElementaryIdentityModels.elementary G n)].
 unfold raise;rewrite packet_rename. eapply (with_point _ (up 2 B) (Var 1) (Var 0) _ _ _ (up 2 U) _);
 [apply here|relax PM|relax PJ|relax (push 2 C G _ BS)|relax (push 2 C G _ BW)].
Defined.
End ArithmeticFusedSmallIdentity.
Print Assumptions ArithmeticFusedSmallIdentity.bounded_identity.
