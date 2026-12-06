(** The index selected by original Shift receives the constructed shifted
    value under alignment. Accepted destination lookups agree with that witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentLookupFunctionality ArithmeticIndexBump ArithmeticEnvironmentMapSetup
 ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticAlignedLookupSyntax ArithmeticAlignedLookup.
Module ArithmeticAlignedLookupAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIndexBump.ArithmeticIndexBump ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup
 ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax
 ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction ArithmeticAlignedLookupSyntax.ArithmeticAlignedLookupSyntax.
Definition at_index G P Y U k j F i q u (HR:derives G (result P Y U k j F i u)) (HQ:derives G (bump j i q)) :
 derives G (certificate P Y U k F q u).
Proof.
 eapply or_elim;[exact HQ| |].
 - eapply ArithmeticMappedLookupSyntax.index_equal;[apply symmetry;eapply and_right;apply here|].
   eapply imp_elim;[eapply and_left;apply under;exact HR|eapply and_left;apply here].
 - eapply ArithmeticMappedLookupSyntax.index_equal;[apply symmetry;eapply and_right;apply here|].
   eapply imp_elim;[eapply and_right;apply under;exact HR|eapply and_left;apply here].
Defined.
Definition lookup_naturality G P Y U k j E F i q u v (HM:derives G (conditions P))
 (MT:derives G (output_model P Y U)) (CY:derives G (Le (limit P) Y)) (BJ:derives G (Le j (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HL:derives G (get P E i u)) (HR:derives G (get P F q v))
 (HQ:derives G (bump j i q)) : derives G (shifted P k u v).
Proof.
 pose proof (ArithmeticAlignedLookup.lookup_transport G P Y U k j E F i u HM MT CY BJ (get_field G P F q v 0 HR) HI HL) as HC.
 pose proof (at_index G P Y U k j F i q u HC HQ) as HV.
 pose proof (ArithmeticEnvironmentInsertionBounds.export G (worker_bound P) Y (syntax_table P) (Succ (syntax_bound P)) (worker_table P) U EnvGet [F;q;v]
  (worker_model G P (core G P HM)) MT CY HR) as HU.
 pose proof (renaming _ _ S MT) as PT;rewrite output_model_rename in PT.
 pose proof (renaming _ _ S HU) as PU;rewrite ArithmeticHereditaryFacts.fact_rename in PU;cbn [map] in PU.
 eapply ex_elim;[exact HV|].
 unfold shift_formula;rewrite shifted_rename.
 eapply transport;[|eapply and_right;eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;[apply under;exact PT| |apply under;exact PU].
 eapply and_left;eapply and_right;apply here.
Defined.
End ArithmeticAlignedLookupAgreement.
Print Assumptions ArithmeticAlignedLookupAgreement.at_index.
Print Assumptions ArithmeticAlignedLookupAgreement.lookup_naturality.
