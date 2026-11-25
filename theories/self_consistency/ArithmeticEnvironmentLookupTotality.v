(** Complete source-list induction proves lookup totality for scoped lists. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupTotalSyntax ArithmeticEnvironmentLookupTotalNodes.
Module ArithmeticEnvironmentLookupTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction
  ArithmeticEnvironmentLookupTotalSyntax.ArithmeticEnvironmentLookupTotalSyntax.
Definition empty_case G W R d T Y U E n k i (HI:derives G (Le (Succ i) k)) :
  branch scope_empty G W R d T (Succ W) (query EnvScope [n;k;E]) (certificate W Y U E i).
Proof.
  pose proof (push 1 W G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_empty R d T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 1 eq_refl (here _ _)) as HK end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|].
  eapply forward;[apply arithmetic,order_zero|].
  eapply right_equality;[apply symmetry;exact HK|apply under;exact PI].
Defined.
Definition extension_case G W R d T Y U E n k i
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W T Y U) E))
  (BE:derives G (Le E W)) (BI:derives G (Le i W)) (HI:derives G (Le (Succ i) k)) :
  branch scope_extension G W R d T (Succ W) (query EnvScope [n;k;E]) (certificate W Y U E i).
Proof.
  pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
  pose proof (push 4 W G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  pose proof (push 4 W G _ HI) as PH;unfold raise in PH;cbn [rename_formula rename_term] in PH.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_extension R d T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension R d T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C scope_extension R d T (Succ W) (query EnvScope [n;k;E])
      0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
  eapply environment_equal;[exact HE|].
  eapply ArithmeticEnvironmentLookupTotalNodes.extension_node;
    [apply under;exact PT|apply under;exact PC| | |apply under;exact PI| | |exact HC].
  - eapply left_equality;[apply symmetry;exact HE|apply under;exact PE].
  - apply under;exact (variable_bound 4 W G 3 ltac:(lia)).
  - eapply right_equality;[apply symmetry;exact HK|apply under;exact PH].
  - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]].
Defined.
Definition point_step G W R d T Y U E n k i
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W T Y U) E))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HI:derives G (Le (Succ i) k)) : derives G (certificate W Y U E i).
Proof.
  assert (BE:derives G (Le E W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvScope) [n;k;E] 2 HS)).
  assert (BI:derives G (Le i W)).
  { eapply transitive;[apply successor_right,reflexive|eapply transitive;[exact HI|]].
    apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvScope) [n;k;E] 1 HS). }
  eapply cases;[|exact HM|exact HS].
  split;[exact (empty_case G W R d T Y U E n k i HI)|].
  split;[exact (extension_case G W R d T Y U E n k i MT CY HP BE BI HI)|exact tt].
Defined.
Definition at_step G W R d T Y U E
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W T Y U) E)) : derives G (at_code W T Y U E).
Proof.
  pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 3 W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PM|relax PT|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_total G W R d T Y U
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y)) : derives G (All (property W T Y U)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[relax PM|relax PT|relax PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T Y U)) end.
  apply here.
Defined.
Definition lookup_total G W R d T Y U E n k i
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HS:derives G (fact T (Succ W) EnvScope [n;k;E]))
  (HI:derives G (Le (Succ i) k)) : derives G (certificate W Y U E i).
Proof.
  pose proof (all_elim G _ E (all_total G W R d T Y U HM MT CY)) as HP;rewrite property_inst in HP.
  exact (use_at G W T Y U E n k i HP HS HI).
Defined.
End ArithmeticEnvironmentLookupTotality.
Print Assumptions ArithmeticEnvironmentLookupTotality.all_total.
Print Assumptions ArithmeticEnvironmentLookupTotality.lookup_total.
