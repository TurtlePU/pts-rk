(** Expose the actual replacement in a zero-cutoff SubstituteForm. The
    worker rule's bound environment is identified with the explicit singleton
    by its enclosing Push and functionality of Identity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticPushEnvironmentValues.
Module ArithmeticTypedSourceSubstitutionExposure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.

Definition substitution_branch G B W R T r n I u t v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (model W R (Succ B) T (Succ W))) (ID:derives G (fact T (Succ W) Identity [n;I])):
 branch substitute_form G W R (Succ B) T (Succ W) (query SubstituteForm [r;Zero;n;t;u;v])
 (fact T (Succ W) Replace [r;n;binary GExtend I u;t;v]).
Proof.
 pose proof (push 7 W G _ MR) as PM;unfold raise in PM;rewrite ArithmeticCheckerFacts.model_rename in PM;cbn [rename_term] in PM.
 pose proof (push 7 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT;cbn [rename_term] in PT.
 pose proof (push 7 W G _ ID) as PD;unfold raise in PD;rewrite ArithmeticHereditaryFacts.fact_rename in PD;cbn [map rename_term] in PD.
 unfold branch,raise;rewrite ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term];rewrite binary_rename.
 match goal with |-derives ?C _=>
   let arg:=constr:(argument C substitute_form R (Succ B) T (Succ W) (slot SubstituteForm) [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] [r;Zero;n;t;u;v]) in
   pose proof (arg 0 eq_refl (here _ _)) as Er;pose proof (arg 1 eq_refl (here _ _)) as Ez;
   pose proof (arg 2 eq_refl (here _ _)) as En;pose proof (arg 3 eq_refl (here _ _)) as Et;
   pose proof (arg 4 eq_refl (here _ _)) as Eu;pose proof (arg 5 eq_refl (here _ _)) as Ev;
   pose proof (recursive_premise C substitute_form R (Succ B) T (Succ W) (query SubstituteForm [r;Zero;n;t;u;v]) 0 (slot Push)
    [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as PU;
   pose proof (recursive_premise C substitute_form R (Succ B) T (Succ W) (query SubstituteForm [r;Zero;n;t;u;v]) 1 (slot Replace)
    [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RE end.
 match goal with |-derives ?C _=>assert (HP:derives C (fact (up 7 T) (Succ (up 7 W)) Push [Zero;up 7 n;up 7 u;Var 6])) end.
 { eapply transport;[|exact PU]. split;[exact Ez|split;[exact En|split;[exact Eu|split;[apply eq_reflexivity|exact tt]]]]. }
 match goal with |-derives ?C _=>assert (EE:derives C (Eq (Var 6) (binary GExtend (up 7 I) (up 7 u)))) end.
 { eapply ArithmeticPushEnvironmentValues.base_value;[apply under;exact PM|apply under;exact PT|apply under;exact PD|exact HP]. }
 eapply transport;[|exact RE]. split;[exact Er|split;[|split;[exact EE|split;[exact Et|split;[exact Ev|exact tt]]]]].
 eapply transitivity;[apply addition;[exact Ez|exact En]|apply ArithmeticAdditionOrder.left_zero].
Defined.
Theorem replace G B W R T r n I u t v (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (model W R (Succ B) T (Succ W))) (ID:derives G (fact T (Succ W) Identity [n;I]))
 (SF:derives G (fact T (Succ W) SubstituteForm [r;Zero;n;t;u;v])):
 derives G (fact T (Succ W) Replace [r;n;binary GExtend I u;t;v]).
Proof. eapply (cases G SubstituteForm W R (Succ B) T (Succ W) [r;Zero;n;t;u;v]);[split;[eapply substitution_branch;[exact MR|exact MT|exact ID]|exact tt]|exact MT|exact SF]. Qed.
End ArithmeticTypedSourceSubstitutionExposure.
Print Assumptions ArithmeticTypedSourceSubstitutionExposure.replace.
