(** Constructed lookup transport agrees with every accepted destination
    lookup. Its original Shift conclusion is constructed, not a hypothesis. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentMapSetup
 ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookup.
Module ArithmeticMappedLookupAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup
 ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction.
Definition lookup_naturality G P Y U k E F i u v (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y))
 (HI:derives G (mapped P k E F)) (HL:derives G (get P E i u)) (HR:derives G (get P F i v)) : derives G (shifted P k u v).
Proof.
 pose proof (ArithmeticEnvironmentInsertionBounds.export G (worker_bound P) Y (syntax_table P) (Succ (syntax_bound P)) (worker_table P) U EnvGet [F;i;v]
  (worker_model G P HM) MT CY HR) as HU.
 pose proof (renaming _ _ S MT) as PT;rewrite output_model_rename in PT.
 pose proof (renaming _ _ S HU) as PU;rewrite ArithmeticHereditaryFacts.fact_rename in PU;cbn [map] in PU.
 eapply ex_elim;[exact (ArithmeticMappedLookup.lookup_transport G P Y U k E F i u HM MT CY (get_field G P F i v 0 HR) HI HL)|].
 unfold shift_formula;rewrite shifted_rename.
 eapply transport;[|eapply and_right;eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;[apply under;exact PT| |apply under;exact PU].
 eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticMappedLookupAgreement.
Print Assumptions ArithmeticMappedLookupAgreement.lookup_naturality.
