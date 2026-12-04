(** Replacement at application constructs both recursive replacements and
    the intermediate application before installing the original parent rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticHereditaryConstructors ArithmeticHereditaryNormal ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionUse ArithmeticWorkerConstructionInputs.
Module ArithmeticWorkerConstructionApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Definition finish G P r n k F c d x y v
 (HM:derives G (conditions P))
 (BR:derives G (Le r (range_bound P))) (BN:derives G (Le (Succ n) (range_bound P)))
 (BF:derives G (Le F (range_bound P))) (BT:derives G (Le (binary TApp c d) (range_bound P)))
 (HC:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;Succ n;F;c;x])) (HD:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;Succ n;F;d;y]))
 (HA:derives G (application_witness P r (Succ n) x y k v)) : derives G (replace_witness P r (Succ n) k F (binary TApp c d) v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBT.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite fact_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite fact_rename in PHD;cbn [map rename_term] in PHD;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHD.
 eapply ex_elim;[exact HA|].
 unfold shift_formula;rewrite replace_witness_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticWorkerTransportSyntax.introduce.
 - eapply and_left;apply here.
 - eapply ArithmeticHereditaryConstructors.replace_application.
   + eapply destination_model;apply under;exact PHM.
   + apply under;exact PHC.
   + apply under;exact PHD.
   + eapply and_left;eapply and_right;apply here.
   + eapply ArithmeticWorkerTransportSyntax.head_bound;
     [eapply replacement_cover;apply under;exact PHM|apply under;exact PBR|apply under;exact PBN|apply under;exact PBF|apply under;exact PBT|eapply and_left;apply here].
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition argument G P r n k F c d x f' u' v
 (HM:derives G (conditions P))
 (BR:derives G (Le r (range_bound P))) (BN:derives G (Le (Succ n) (range_bound P)))
 (BF:derives G (Le F (range_bound P))) (BT:derives G (Le (binary TApp c d) (range_bound P)))
 (NF:derives G (normal P n f')) (NU:derives G (normal P n u'))
 (IA:derives G (apply_result P r n f' u' v))
 (HK:derives G (Le k n)) (BK:derives G (Le k (range_bound P)))
 (HC:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;Succ n;F;c;x])) (BX:derives G (Le x (range_bound P)))
 (SX:derives G (shifted P k f' x))
 (ID:derives G (replace_witness P r (Succ n) k F d u')) : derives G (replace_witness P r (Succ n) k F (binary TApp c d) v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBT.
 pose proof (renaming _ _ Datatypes.S NF) as PNF;rewrite normal_rename in PNF;cbn [map rename_term] in PNF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNF.
 pose proof (renaming _ _ Datatypes.S NU) as PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNU.
 pose proof (renaming _ _ Datatypes.S IA) as PIA;rewrite apply_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;cbn [map rename_term] in PBK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBK.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite fact_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHC.
 pose proof (renaming _ _ Datatypes.S BX) as PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBX.
 pose proof (renaming _ _ Datatypes.S SX) as PSX;rewrite shifted_rename in PSX;cbn [map rename_term] in PSX;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PSX.
 eapply ex_elim;[exact ID|].
 unfold shift_formula;rewrite replace_witness_rename;cbn [rename_term];rewrite binary_rename.
 eapply finish.
 - apply under;exact PHM.
 - apply under;exact PBR.
 - apply under;exact PBN.
 - apply under;exact PBF.
 - apply under;exact PBT.
 - apply under;exact PHC.
 - eapply and_left;eapply and_right;apply here.
 - eapply ArithmeticWorkerConstructionUse.application;
   [apply under;exact PIA|apply under;exact PNF|apply under;exact PNU|apply under;exact PBK|apply under;exact PBX|eapply and_left;apply here|apply under;exact PHK|apply under;exact PSX|eapply and_right;eapply and_right;apply here].
Defined.
Definition compose G P r n k F c d f' u' v
 (HM:derives G (conditions P))
 (BR:derives G (Le r (range_bound P))) (BN:derives G (Le (Succ n) (range_bound P)))
 (BF:derives G (Le F (range_bound P))) (BT:derives G (Le (binary TApp c d) (range_bound P)))
 (NF:derives G (normal P n f')) (NU:derives G (normal P n u'))
 (IA:derives G (apply_result P r n f' u' v))
 (HK:derives G (Le k n)) (BK:derives G (Le k (range_bound P)))
 (IC:derives G (replace_witness P r (Succ n) k F c f'))
 (ID:derives G (replace_witness P r (Succ n) k F d u')) : derives G (replace_witness P r (Succ n) k F (binary TApp c d) v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBF.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBT.
 pose proof (renaming _ _ Datatypes.S NF) as PNF;rewrite normal_rename in PNF;cbn [map rename_term] in PNF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNF.
 pose proof (renaming _ _ Datatypes.S NU) as PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNU.
 pose proof (renaming _ _ Datatypes.S IA) as PIA;rewrite apply_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;cbn [map rename_term] in PBK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBK.
 pose proof (renaming _ _ Datatypes.S ID) as PID;rewrite replace_witness_rename in PID;cbn [map rename_term] in PID;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PID.
 eapply ex_elim;[exact IC|].
 unfold shift_formula;rewrite replace_witness_rename;cbn [rename_term];rewrite binary_rename.
 eapply argument;
 [apply under;exact PHM|apply under;exact PBR|apply under;exact PBN|apply under;exact PBF|apply under;exact PBT|apply under;exact PNF|apply under;exact PNU|apply under;exact PIA|apply under;exact PHK|apply under;exact PBK|eapply and_left;eapply and_right;apply here|eapply and_left;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PID].
Defined.
Definition with_children G mode P r n E f u f' u' v k F c d
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary TApp f u;v]))
 (OF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
 (OU:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
 (IF:derives G (replace_result P r n E f f')) (IU:derives G (replace_result P r n E u u'))
 (IA:derives G (apply_result P r n f' u' v))
 (NE:derives G (source_environment P n E)) (HK:derives G (Le k n))
 (BT:derives G (Le (binary TApp c d) (range_bound P)))
 (RF:derives G (rooted P n F)) (HE:derives G (relation mode P k E F))
 (IC:derives G (input mode P k f c)) (ID:derives G (input mode P k u d)) : derives G (replace_witness P r (Succ n) k F (binary TApp c d) v).
Proof.

 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P n F HM RF) as BF.
 assert (BK:derives G (Le k (range_bound P))) by (eapply transitive;[exact HK|exact (source_field G P Replace _ 1 HM HF)]).
 pose proof (ArithmeticWorkerConstructionUse.replacement G mode P r n E f f' k F c IF NE BK BF (first_child G P TApp c d BT) HK RF HE IC) as CF.
 pose proof (ArithmeticWorkerConstructionUse.replacement G mode P r n E u u' k F d IU NE BK BF (second_child G P TApp c d BT) HK RF HE ID) as CU.
 eapply compose;
 [exact HM|exact (source_field G P Replace _ 0 HM HF)|exact (successor_bound G P n HM (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF))|exact BF|exact BT| | |exact IA|exact HK|exact BK|exact CF|exact CU].
 - exact (ArithmeticHereditaryNormal.replace_normal G (source P) r n E f f' (source_conditions G P HM) OF NE).
 - exact (ArithmeticHereditaryNormal.replace_normal G (source P) r n E u u' (source_conditions G P HM) OU NE).
Defined.
Definition construct G mode P r n E f u f' u' v k F s
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary TApp f u;v]))
 (OF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
 (OU:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
 (IF:derives G (replace_result P r n E f f')) (IU:derives G (replace_result P r n E u u'))
 (IA:derives G (apply_result P r n f' u' v))
 (NE:derives G (source_environment P n E)) (HK:derives G (Le k n))
 (BS:derives G (Le s (range_bound P)))
 (RF:derives G (rooted P n F)) (HE:derives G (relation mode P k E F))
 (HI:derives G (input mode P k (binary TApp f u) s)) : derives G (replace_witness P r (Succ n) k F s v).
Proof.
 pose proof (push 2 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (push 2 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (push 2 (range_bound P) G _ OF) as POF;unfold raise in POF;rewrite fact_rename in POF;cbn [map rename_term] in POF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in POF.
 pose proof (push 2 (range_bound P) G _ OU) as POU;unfold raise in POU;rewrite fact_rename in POU;cbn [map rename_term] in POU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in POU.
 pose proof (push 2 (range_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite replace_result_rename in PIF;cbn [map rename_term] in PIF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIF.
 pose proof (push 2 (range_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite replace_result_rename in PIU;cbn [map rename_term] in PIU;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIU.
 pose proof (push 2 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite apply_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (push 2 (range_bound P) G _ NE) as PNE;unfold raise in PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PNE.
 pose proof (push 2 (range_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (push 2 (range_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (push 2 (range_bound P) G _ RF) as PRF;unfold raise in PRF;rewrite rooted_rename in PRF;cbn [map rename_term] in PRF;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PRF.
 pose proof (push 2 (range_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite relation_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?range_bound_rename,?worker_bound_rename in PHE.
 pose proof (ArithmeticWorkerConstructionInputs.view G mode P AppNode k f u s HM BS HI) as HV.
 unfold ArithmeticWorkerConstructionInputs.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite replace_witness_rename;cbn [rename_term].
 eapply ArithmeticWorkerTransportSyntax.input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply with_children;
 [apply under;exact PHM|apply under;exact PHF|apply under;exact POF|apply under;exact POU|apply under;exact PIF|apply under;exact PIU|apply under;exact PIA|apply under;exact PNE|apply under;exact PHK| |apply under;exact PRF|apply under;exact PHE|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
 eapply left_equality;[eapply and_left;apply here|apply under;exact PBS].
Defined.
End ArithmeticWorkerConstructionApplication.
Print Assumptions ArithmeticWorkerConstructionApplication.construct.
