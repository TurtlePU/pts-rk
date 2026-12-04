(** Complete bounded source-code induction constructs lookup transport
    through a pointwise environment map at any fixed cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution ArithmeticEnvironmentMapView ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookupNodes ArithmeticEnvironmentLookupFunctionality.
Module ArithmeticMappedLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction ArithmeticEnvironmentLookupFunctionality.ArithmeticEnvironmentLookupFunctionality.
Definition point_case G step P Y U k E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HP:derives G (before (property P Y U k) E)) (BI:derives G (Le i (worker_bound P))) (HS:derives G (mapped P k E F)) :
 branch (clause step) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
 (query EnvGet [E;i;u]) (certificate P Y U k F i u).
Proof.
 unfold branch;set (m:=local_count (body (clause step))) in *.
 pose proof (push m (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push m (worker_bound P) G _ MT) as PT;unfold raise in PT;rewrite output_model_rename in PT.
 pose proof (push m (worker_bound P) G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push m (worker_bound P) G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 pose proof (push m (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push m (worker_bound P) G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
 pose proof (push m (worker_bound P) G _ HS) as PS;unfold raise in PS;rewrite mapped_rename in PS.
 unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C (clause step) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvGet)
   [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 0 (head_exact step) (here _ _)) as HE;
  pose proof (argument C (clause step) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvGet)
   [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 1 (head_exact step) (here _ _)) as HI;
  pose proof (argument C (clause step) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) (slot EnvGet)
   [binary GExtend (Var 0) (Var 1);index step;output step] [E;i;u] 2 (head_exact step) (here _ _)) as HO;
  assert (HN:derives C (mapped (up_parameters m P) (up m k) (binary GExtend (Var 0) (Var 1)) (up m F))) by
   (eapply transport;[|apply under;exact PS];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]]]) end.
 eapply input_equal;[exact HO|];eapply index_equal;[exact HI|].
 destruct step.
 - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
   match goal with |-derives ?C _=>pose proof (recursive_premise C get_successor (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P))
    (query EnvGet [E;i;u]) 0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
   eapply (ArithmeticMappedLookupNodes.successor_case _ (up_parameters 4 P));
    [apply under;exact PM|apply under;exact PT|apply under;exact PC|apply under;exact PF| | |exact HG|exact HN].
   + eapply left_equality;[apply symmetry;exact HI|apply under;exact PI].
   + eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]].
 - cbn [clause index output] in *;unfold m in *;cbn [local_count] in *.
   eapply (ArithmeticMappedLookupNodes.zero_case _ (up_parameters 2 P));
    [apply under;exact PM|apply under;exact PT|apply under;exact PC|apply under;exact PF|exact HN].
Defined.
Definition point_step G P Y U k E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HP:derives G (before (property P Y U k) E)) (HS:derives G (mapped P k E F)) (HG:derives G (get P E i u)) : derives G (certificate P Y U k F i u).
Proof.
 pose proof (get_field G P E i u 1 HG) as BI.
 eapply (ArithmeticHereditaryFacts.cases G EnvGet);[|exact (worker_model G P HM)|exact HG].
 split;[exact (point_case G false P Y U k E F i u HM MT CY BF HP BI HS)|split;[exact (point_case G true P Y U k E F i u HM MT CY BF HP BI HS)|exact tt]].
Defined.
Definition at_step G P Y U k E (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (HP:derives G (before (property P Y U k) E)) : derives G (at_code P Y U k E).
Proof.
 pose proof (push 3 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (worker_bound P) G _ MT) as PT;unfold raise in PT;rewrite output_model_rename in PT.
 pose proof (push 3 (worker_bound P) G _ CY) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 3 (worker_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (point_step _ (up_parameters 3 P));[relax PM|relax PT|relax PC| |relax PP|apply under,here|apply here].
 apply under,under;exact (variable_bound 3 (worker_bound P) G 2 ltac:(lia)).
Defined.
Definition all_transport G P Y U k (HM:derives G (conditions P)) (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) : derives G (All (property P Y U k)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MT) as PT;rewrite output_model_rename in PT.
 pose proof (renaming _ _ S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PT|relax PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P Y U k)) end;apply here.
Defined.
Definition lookup_transport G P Y U k E F i u (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BF:derives G (Le F (worker_bound P)))
 (HS:derives G (mapped P k E F)) (HG:derives G (get P E i u)) : derives G (certificate P Y U k F i u).
Proof. pose proof (all_elim G _ E (all_transport G P Y U k HM MT CY)) as HP;rewrite property_inst in HP;exact (use_at G P Y U k E F i u HP BF HS HG). Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (let P:=EnvironmentMapParameters (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) in Imp (conditions P) (Imp (output_model P (Var 2) (Var 1)) (Imp (Le (limit P) (Var 2)) (All (property P (Var 2) (Var 1) (Var 0))))))))))))))))).
Proof. do 11 apply all_intro;do 3 apply imp_intro;eapply all_transport;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticMappedLookup.
Print Assumptions ArithmeticMappedLookup.all_transport.
Print Assumptions ArithmeticMappedLookup.lookup_transport.
Print Assumptions ArithmeticMappedLookup.universal.
