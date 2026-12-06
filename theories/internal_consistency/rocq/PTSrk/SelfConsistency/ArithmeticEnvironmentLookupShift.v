(** Complete bounded induction transports every actual environment lookup
    through an actual environment shift and constructs the shifted value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupShiftSyntax ArithmeticEnvironmentLookupShiftNodes.
Module ArithmeticEnvironmentLookupShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupFunctionality.ArithmeticEnvironmentLookupFunctionality
  ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction
  ArithmeticEnvironmentLookupShiftSyntax.ArithmeticEnvironmentLookupShiftSyntax.
Definition point_case G step W R d T Y U E F i u
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W R d T Y U) E))
  (BI:derives G (Le i W))
  (HS:derives G (fact T (Succ W) EnvShift [E;F])) :
  branch (clause step) G W R d T (Succ W) (query EnvGet [E;i;u]) (certificate W R d Y U F i u).
Proof.
  unfold branch;set (m:=local_count (body (clause step))) in *.
  pose proof (push m W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push m W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push m W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push m W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push m W G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  pose proof (push m W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 0 (head_exact step) (here _ _)) as HE;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 1 (head_exact step) (here _ _)) as HI;
    pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
      [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 2 (head_exact step) (here _ _)) as HO;
    assert (HN:derives C (fact (up m T) (Succ (up m W)) EnvShift [binary GExtend (Var 0) (Var 1);up m F]))
      by (eapply transport;[|apply under;exact PS];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]]) end.
  eapply input_equal;[exact HO|];eapply index_equal;[exact HI|].
  destruct step.
  - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
    match goal with |-derives ?C _=>
      pose proof (recursive_premise C get_successor R d T (Succ W) (query EnvGet [E;i;u])
        0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
    eapply ArithmeticEnvironmentLookupShiftNodes.successor_case;
      [apply under;exact PM|apply under;exact PT|apply under;exact PC| | |exact HN|exact HC].
    + eapply left_equality;[apply symmetry;exact HI|apply under;exact PI].
    + eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]].
  - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
    eapply ArithmeticEnvironmentLookupShiftNodes.zero_case;
      [apply under;exact PM|apply under;exact PT|apply under;exact PC|exact HN].
Defined.
Definition point_step G W R d T Y U E F i u
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W R d T Y U) E))
  (HS:derives G (fact T (Succ W) EnvShift [E;F]))
  (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate W R d Y U F i u).
Proof.
  assert (BI:derives G (Le i W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvGet) [E;i;u] 1 HG)).
  eapply cases;[|exact HM|exact HG].
  split;[exact (point_case G false W R d T Y U E F i u HM MT CY HP BI HS)|].
  split;[exact (point_case G true W R d T Y U E F i u HM MT CY HP BI HS)|exact tt].
Defined.
Definition at_step G W R d T Y U E
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HP:derives G (before (property W R d T Y U) E)) : derives G (at_code W R d T Y U E).
Proof.
  pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 3 W G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PM|relax PT|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_transport G W R d T Y U
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y)) : derives G (All (property W R d T Y U)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[relax PM|relax PT|relax PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W R d T Y U)) end.
  apply here.
Defined.
Definition lookup_transport G W R d T Y U E F i u
  (HM:derives G (model W R d T (Succ W)))
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (HS:derives G (fact T (Succ W) EnvShift [E;F]))
  (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate W R d Y U F i u).
Proof.
  pose proof (all_elim G _ E (all_transport G W R d T Y U HM MT CY)) as HP;rewrite property_inst in HP.
  exact (use_at G W R d T Y U E F i u HP HS HG).
Defined.
End ArithmeticEnvironmentLookupShift.
Print Assumptions ArithmeticEnvironmentLookupShift.all_transport.
Print Assumptions ArithmeticEnvironmentLookupShift.lookup_transport.
