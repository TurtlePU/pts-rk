(** Construct actual destination replacement for mapped variables; lookup success is derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryCarrier ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticEnvironmentMapSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookup ArithmeticWorkerTransportSyntax.
Module ArithmeticWorkerTransportVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax.

Definition export_lookup G P Z V F i u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z))
 (HG:derives G (fact (lookup_table P) (Succ (lookup_bound P)) (slot EnvGet) [F;i;u])) :
 derives G (fact V (Succ Z) (slot EnvGet) [F;i;u]).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;[exact CZ| |exact (original_model G P HM)|exact (completion_model G P HM)|exact (lookup_model G P HM)|exact HZ|exact HG].
 exact (ArithmeticEnvironmentMapSetup.syntax_capacity G (base P) (map_conditions G P HM)).
Defined.
Definition from_lookup G P Z V r n k F a i u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TVar a) (worker_bound P)))
 (HN:derives G (fact (completion_table P) (Succ (completion_bound P)) Natural [a;i]))
 (HL:derives G (ArithmeticMappedLookupSyntax.certificate (base P) (lookup_bound P) (lookup_table P) k F i u)) :
 derives G (certificate P Z V r n k F (unary TVar a) u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ.
 pose proof (renaming _ _ Datatypes.S CZ) as PCZ;cbn [rename_formula] in PCZ;cbn [map rename_term] in PCZ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;cbn [rename_formula] in PCH;rewrite replacement_limit_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite unary_rename in PBT;cbn [map rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN.

 eapply ex_elim;[exact HL|].
 unfold shift_formula;rewrite certificate_rename,unary_rename.
 eapply introduce;[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
 eapply ArithmeticHereditaryConstructors.replace_variable.
 - apply under;exact PHZ.
 - eapply export_lookup;[apply under;exact PHM|apply under;exact PHZ|apply under;exact PCZ|eapply and_left;eapply and_right;apply here].
 - apply under;exact PHN.
 - eapply head_bound;[apply under;exact PCH|apply under;exact PBR|apply under;exact PBN|apply under;exact PBF|apply under;exact PBT|eapply and_left;apply here].
Defined.
Definition mapped_variable G P Z V r n k E F a i u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TVar a) (worker_bound P)))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (mapped P k E F)) : derives G (certificate P Z V r n k F (unary TVar a) u).
Proof.
 eapply from_lookup;[exact HM|exact HZ|exact CZ|exact CH|exact BR|exact BN|exact BF|exact BT| |].
 - exact (ArithmeticHereditaryNaturalityOperations.export G P Natural [a;i] HM HN).
 - exact (ArithmeticMappedLookup.lookup_transport G (base P) (lookup_bound P) (lookup_table P) k E F i u
    (map_conditions G P HM) (lookup_model G P HM) (lookup_capacity G P HM) BF HE HG).
Defined.
End ArithmeticWorkerTransportVariables.
Print Assumptions ArithmeticWorkerTransportVariables.export_lookup.
Print Assumptions ArithmeticWorkerTransportVariables.from_lookup.
Print Assumptions ArithmeticWorkerTransportVariables.mapped_variable.
