(** Actual product and lambda worker construction from the two recursive witnesses and the original lifted environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNaturalitySetup ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportSyntax ArithmeticPolynomialWorkerOutput.
Module ArithmeticPolynomialWorkerBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax ArithmeticPolynomialWorkerOutput.ArithmeticPolynomialWorkerOutput.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.

Definition binder_node (lam:bool):=if lam then LamNode else PiNode.
Lemma binder_next lam k : next (binder_node lam) k=Succ k.
Proof. destruct lam;reflexivity. Qed.
Definition from_parts G P B0 R0 Z V lam r n k F D a b c d x y
 (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B0 R0 (Succ B0))) (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (replacement_limit P) Z)) (CC:derives G (Le (composite_query P) (completion_bound P)))
 (HC:derives G (Le (shift_limit B0) (completion_bound P))) (BW:derives G (Le (output_limit B0) (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (fact R0 (Succ B0) Scope [n;binary (tag (binder_node lam)) a b]))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (BT:derives G (Le (binary (tag (binder_node lam)) c d) (worker_bound P)))
 (HE:derives G (fact V (Succ Z) (slot EnvShift) [F;D]))
 (BX:derives G (Le x (worker_bound P)))
 (HA:derives G (fact V (Succ Z) (slot Replace) [r;Succ n;F;c;x])) (SX:derives G (shifted P k a x))
 (BY:derives G (Le y (worker_bound P)))
 (HB:derives G (fact V (Succ Z) (slot Replace) [r;Succ (Succ n);lifted D;d;y]))
 (SY:derives G (shifted P (Succ k) b y)) : derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ n) k F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) a b)).
Proof.
 assert (SH:derives G (shifted P k (binary (tag (binder_node lam)) a b) (binary (tag (binder_node lam)) x y))).
 { eapply composite_shift;[exact HM|exact CC|exact BW|exact HK|exact HS|exact BX|exact BY|exact SX|];rewrite binder_next;exact SY. }
 pose proof (output_bound G P B0 R0 n k _ _ HM MR HC BW HK HS SH) as BO.
 eapply ArithmeticWorkerTransportSyntax.introduce;[exact BO| |exact SH].
 destruct lam;cbn [binder_node tag] in *;
 [eapply ArithmeticHereditaryConstructors.replace_lambda|eapply ArithmeticHereditaryConstructors.replace_product];
 first [exact HZ|exact HA|exact HE|exact HB|eapply ArithmeticWorkerTransportSyntax.head_bound;eassumption].
Defined.
Definition from_body G P B0 R0 Z V lam r n k F D a b c d x
 (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B0 R0 (Succ B0))) (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (replacement_limit P) Z)) (CC:derives G (Le (composite_query P) (completion_bound P)))
 (HC:derives G (Le (shift_limit B0) (completion_bound P))) (BW:derives G (Le (output_limit B0) (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (fact R0 (Succ B0) Scope [n;binary (tag (binder_node lam)) a b]))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (BT:derives G (Le (binary (tag (binder_node lam)) c d) (worker_bound P)))
 (HE:derives G (fact V (Succ Z) (slot EnvShift) [F;D]))
 (BX:derives G (Le x (worker_bound P)))
 (HA:derives G (fact V (Succ Z) (slot Replace) [r;Succ n;F;c;x])) (SX:derives G (shifted P k a x))
 (CB:derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ (Succ n)) (Succ k) (lifted D) d b)) : derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ n) k F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename in PHM.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [map rename_term] in PMR;rewrite ?binary_rename,?lifted_rename in PMR.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ;rewrite ?binary_rename,?lifted_rename in PHZ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;cbn [rename_formula] in PCH;rewrite replacement_limit_rename in PCH;cbn [map rename_term] in PCH;rewrite ?binary_rename,?lifted_rename in PCH.
 pose proof (renaming _ _ Datatypes.S CC) as PCC;cbn [rename_formula] in PCC;rewrite composite_query_rename in PCC;cbn [map rename_term] in PCC;rewrite ?binary_rename,?lifted_rename in PCC.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite shift_limit_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?lifted_rename in PHC.
 pose proof (renaming _ _ Datatypes.S BW) as PBW;cbn [rename_formula] in PBW;rewrite output_limit_rename in PBW;cbn [map rename_term] in PBW;rewrite ?binary_rename,?lifted_rename in PBW.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?lifted_rename in PHS.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?lifted_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename,?lifted_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename,?lifted_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename,?lifted_rename in PBT.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite fact_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?lifted_rename in PHE.
 pose proof (renaming _ _ Datatypes.S BX) as PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX;rewrite ?binary_rename,?lifted_rename in PBX.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?lifted_rename in PHA.
 pose proof (renaming _ _ Datatypes.S SX) as PSX;rewrite shifted_rename in PSX;cbn [map rename_term] in PSX;rewrite ?binary_rename,?lifted_rename in PSX.
 eapply ex_elim;[exact CB|].
 unfold shift_formula;rewrite ArithmeticWorkerTransportSyntax.certificate_rename;cbn [rename_term];rewrite !binary_rename.
 eapply from_parts.
 - apply under;exact PHM.
 - apply under;exact PMR.
 - apply under;exact PHZ.
 - apply under;exact PCH.
 - apply under;exact PCC.
 - apply under;exact PHC.
 - apply under;exact PBW.
 - apply under;exact PHK.
 - apply under;exact PHS.
 - apply under;exact PBR.
 - apply under;exact PBN.
 - apply under;exact PBF.
 - apply under;exact PBT.
 - apply under;exact PHE.
 - apply under;exact PBX.
 - apply under;exact PHA.
 - apply under;exact PSX.
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G P B0 R0 Z V lam r n k F D a b c d
 (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B0 R0 (Succ B0))) (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (replacement_limit P) Z)) (CC:derives G (Le (composite_query P) (completion_bound P)))
 (HC:derives G (Le (shift_limit B0) (completion_bound P))) (BW:derives G (Le (output_limit B0) (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (fact R0 (Succ B0) Scope [n;binary (tag (binder_node lam)) a b]))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (BT:derives G (Le (binary (tag (binder_node lam)) c d) (worker_bound P)))
 (HE:derives G (fact V (Succ Z) (slot EnvShift) [F;D]))
 (CA:derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ n) k F c a))
 (CB:derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ (Succ n)) (Succ k) (lifted D) d b)) : derives G (ArithmeticWorkerTransportSyntax.certificate P Z V r (Succ n) k F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename in PHM.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [map rename_term] in PMR;rewrite ?binary_rename,?lifted_rename in PMR.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ;rewrite ?binary_rename,?lifted_rename in PHZ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;cbn [rename_formula] in PCH;rewrite replacement_limit_rename in PCH;cbn [map rename_term] in PCH;rewrite ?binary_rename,?lifted_rename in PCH.
 pose proof (renaming _ _ Datatypes.S CC) as PCC;cbn [rename_formula] in PCC;rewrite composite_query_rename in PCC;cbn [map rename_term] in PCC;rewrite ?binary_rename,?lifted_rename in PCC.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite shift_limit_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?lifted_rename in PHC.
 pose proof (renaming _ _ Datatypes.S BW) as PBW;cbn [rename_formula] in PBW;rewrite output_limit_rename in PBW;cbn [map rename_term] in PBW;rewrite ?binary_rename,?lifted_rename in PBW.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?lifted_rename in PHS.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?lifted_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename,?lifted_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename,?lifted_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename,?lifted_rename in PBT.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite fact_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?lifted_rename in PHE.
 pose proof (renaming _ _ Datatypes.S CB) as PCB;rewrite ArithmeticWorkerTransportSyntax.certificate_rename in PCB;cbn [map rename_term] in PCB;rewrite ?binary_rename,?lifted_rename in PCB.
 eapply ex_elim;[exact CA|].
 unfold shift_formula;rewrite ArithmeticWorkerTransportSyntax.certificate_rename;cbn [rename_term];rewrite !binary_rename.
 eapply from_body.
 - apply under;exact PHM.
 - apply under;exact PMR.
 - apply under;exact PHZ.
 - apply under;exact PCH.
 - apply under;exact PCC.
 - apply under;exact PHC.
 - apply under;exact PBW.
 - apply under;exact PHK.
 - apply under;exact PHS.
 - apply under;exact PBR.
 - apply under;exact PBN.
 - apply under;exact PBF.
 - apply under;exact PBT.
 - apply under;exact PHE.
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
 - apply under;exact PCB.
Defined.
End ArithmeticPolynomialWorkerBinders.
Print Assumptions ArithmeticPolynomialWorkerBinders.from_parts.
Print Assumptions ArithmeticPolynomialWorkerBinders.construct.
