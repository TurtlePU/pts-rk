(** Beta application and cutoff-zero substitution consume their constructed recursive results. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNaturalitySetup ArithmeticFactTransport ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults.
Module ArithmeticWorkerTransportBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticFactTransport.ArithmeticFactTransport ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults.ArithmeticWorkerTransportResults.

Definition from_substitution G P Z V r n a t z k v (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (application_limit P) Z)) (BR:derives G (Le (Succ r) (worker_bound P)))
 (BN:derives G (Le n (worker_bound P))) (BF:derives G (Le (binary TLam a t) (worker_bound P))) (BZ:derives G (Le z (worker_bound P)))
 (HS:derives G (substitution P Z V r Zero n t z k v)) : derives G (application P Z V (Succ r) n (binary TLam a t) z k v).
Proof.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ;rewrite ?binary_rename in PHZ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;cbn [rename_formula] in PCH;rewrite application_limit_rename in PCH;cbn [map rename_term] in PCH;rewrite ?binary_rename in PCH.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BZ) as PBZ;cbn [rename_formula] in PBZ;cbn [map rename_term] in PBZ;rewrite ?binary_rename in PBZ.

 eapply ex_elim;[exact HS|].
 unfold shift_formula;rewrite application_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticWorkerTransportResults.introduce;[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
 eapply ArithmeticHereditaryConstructors.apply_beta.
 - apply under;exact PHZ.
 - eapply and_left;eapply and_right;apply here.
 - eapply application_head;[apply under;exact PCH|apply under;exact PBR|apply under;exact PBN|apply under;exact PBF|apply under;exact PBZ|eapply and_left;apply here].
Defined.
Definition from_replacement G P Z V r n F s z k v (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (substitution_limit P) Z)) (BR:derives G (Le r (worker_bound P)))
 (BN:derives G (Le n (worker_bound P))) (BT:derives G (Le s (worker_bound P))) (BZ:derives G (Le z (worker_bound P)))
 (HP:derives G (fact V (Succ Z) (slot Push) [Zero;n;z;F]))
 (HR:derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r n k F s v)) :
 derives G (substitution P Z V r Zero n s z k v).
Proof.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ;rewrite ?binary_rename in PHZ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;cbn [rename_formula] in PCH;rewrite substitution_limit_rename in PCH;cbn [map rename_term] in PCH;rewrite ?binary_rename in PCH.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BZ) as PBZ;cbn [rename_formula] in PBZ;cbn [map rename_term] in PBZ;rewrite ?binary_rename in PBZ.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite fact_rename in PHP;cbn [map rename_term] in PHP;rewrite ?binary_rename in PHP.

 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite substitution_rename;cbn [rename_term].
 eapply ArithmeticWorkerTransportResults.introduce;[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
 eapply ArithmeticHereditaryConstructors.substitute.
 - apply under;exact PHZ.
 - apply under;exact PHP.
 - eapply transport;[|eapply and_left;eapply and_right;apply here].
   split;[apply eq_reflexivity|split;[apply symmetry;apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
 - eapply substitution_head;[apply under;exact PCH|apply under;exact PBR|apply zero|apply under;exact PBN|apply under;exact PBT|apply under;exact PBZ|eapply and_left;apply here].
Defined.
End ArithmeticWorkerTransportBeta.
Print Assumptions ArithmeticWorkerTransportBeta.from_substitution.
Print Assumptions ArithmeticWorkerTransportBeta.from_replacement.
