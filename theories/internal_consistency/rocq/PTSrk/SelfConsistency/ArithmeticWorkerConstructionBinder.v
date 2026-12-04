(** Construct the full binder environment, then both child workers.
    The shared input view retains lambda annotations in both modes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportBinders ArithmeticWorkerEnvironmentStep ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionInputs ArithmeticWorkerConstructionBinderCore.
Module ArithmeticWorkerConstructionBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Import ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders.
Definition with_children G mode P lam r n E X a b a' b' k F c d
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace)
 [r;n;E;binary (tag (binder_node lam)) a b;binary (tag (binder_node lam)) a' b']))
 (IA:derives G (replace_result P r n E a a')) (IB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (OS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (BX:derives G (Le (lifted X) (worker_bound P))) (NE:derives G (source_environment P n E))
 (HK:derives G (Le k n))
 (BS:derives G (Le (binary (tag (binder_node lam)) c d) (range_bound P)))
 (RF:derives G (rooted P n F)) (HE:derives G (relation mode P k E F))
 (IC:derives G (input mode P k a c)) (ID:derives G (input mode P (Succ k) b d)) : derives G (replace_witness P r (Succ n) k F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) a' b')).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (renaming _ _ Datatypes.S IA) as PIA;rewrite replace_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (renaming _ _ Datatypes.S IB) as PIB;rewrite replace_result_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIB.
 pose proof (renaming _ _ Datatypes.S OS) as POS;rewrite fact_rename in POS;cbn [map rename_term] in POS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in POS.
 pose proof (renaming _ _ Datatypes.S BX) as PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBX.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PNE.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (renaming _ _ Datatypes.S RF) as PRF;rewrite rooted_rename in PRF;cbn [map rename_term] in PRF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PRF.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite relation_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHE.
 pose proof (renaming _ _ Datatypes.S IC) as PIC;rewrite input_rename in PIC;cbn [map rename_term] in PIC;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIC.
 pose proof (renaming _ _ Datatypes.S ID) as PID;rewrite input_rename in PID;cbn [map rename_term] in PID;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PID.
 eapply ex_elim;[exact (ArithmeticWorkerConstructionOperations.state_next G P n F HM (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF) RF)|].
 unfold shift_formula;rewrite replace_witness_rename;cbn [rename_term];rewrite !binary_rename.
 eapply ArithmeticWorkerConstructionBinderCore.construct.
 - apply under;exact PHM.
 - apply under;exact PHF.
 - apply under;exact PIA.
 - apply under;exact PIB.
 - apply under;exact POS.
 - apply under;exact PBX.
 - apply under;exact PNE.
 - apply under;exact PHK.
 - apply under;exact PBS.
 - apply under;exact PRF.
 - eapply and_right;eapply and_right;apply here.
 - apply under;exact PHE.
 - eapply ArithmeticWorkerConstructionOperations.export_lift;[apply under;exact PHM|eapply and_left;eapply and_right;apply here].
 - apply under;exact PIC.
 - apply under;exact PID.
Defined.
Definition construct G mode P lam r n E X a b a' b' k F s
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace)
 [r;n;E;binary (tag (binder_node lam)) a b;binary (tag (binder_node lam)) a' b']))
 (IA:derives G (replace_result P r n E a a')) (IB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (OS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (BX:derives G (Le (lifted X) (worker_bound P))) (NE:derives G (source_environment P n E))
 (HK:derives G (Le k n))
 (BS:derives G (Le s (range_bound P)))
 (RF:derives G (rooted P n F)) (HE:derives G (relation mode P k E F))
 (HI:derives G (input mode P k (binary (tag (binder_node lam)) a b) s)) : derives G (replace_witness P r (Succ n) k F s (binary (tag (binder_node lam)) a' b')).
Proof.
 pose proof (push 2 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (push 2 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (push 2 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite replace_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (push 2 (range_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite replace_result_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIB.
 pose proof (push 2 (range_bound P) G _ OS) as POS;unfold raise in POS;rewrite fact_rename in POS;cbn [map rename_term] in POS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in POS.
 pose proof (push 2 (range_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBX.
 pose proof (push 2 (range_bound P) G _ NE) as PNE;unfold raise in PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PNE.
 pose proof (push 2 (range_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (push 2 (range_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (push 2 (range_bound P) G _ RF) as PRF;unfold raise in PRF;rewrite rooted_rename in PRF;cbn [map rename_term] in PRF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PRF.
 pose proof (push 2 (range_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite relation_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHE.
 pose proof (ArithmeticWorkerConstructionInputs.view G mode P (binder_node lam) k a b s HM BS HI) as HV.
 unfold ArithmeticWorkerConstructionInputs.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite replace_witness_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticWorkerTransportSyntax.input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply with_children.
 - apply under;exact PHM.
 - apply under;exact PHF.
 - apply under;exact PIA.
 - apply under;exact PIB.
 - apply under;exact POS.
 - apply under;exact PBX.
 - apply under;exact PNE.
 - apply under;exact PHK.
 - eapply ArithmeticOrderDeductions.ArithmeticOrderDeductions.left_equality;[eapply and_left;apply here|apply under;exact PBS].
 - apply under;exact PRF.
 - apply under;exact PHE.
 - eapply and_left;eapply and_right;apply here.
 - match goal with |-derives (?A::?C) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as HD end.
   destruct lam;exact HD.
Defined.
End ArithmeticWorkerConstructionBinder.
Print Assumptions ArithmeticWorkerConstructionBinder.construct.
