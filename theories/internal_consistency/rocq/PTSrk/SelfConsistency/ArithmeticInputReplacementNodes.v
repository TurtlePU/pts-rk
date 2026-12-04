(** Construct input-only replacement transport at both annotated binders
    and application. The latter reuses the original successful Apply call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionMode ArithmeticWorkerTransportBinders ArithmeticEnvironmentInsertionLift ArithmeticWorkerEnvironmentStep ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionInputs ArithmeticInputReplacementSyntax ArithmeticInputReplacementLeaves.
Module ArithmeticInputReplacementNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticInputReplacementSyntax.ArithmeticInputReplacementSyntax.
Definition binder_parts G P J lam r n E X a b u v k F D c d
 (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (binary (tag (binder_node lam)) a b) (binary (tag (binder_node lam)) u v)))
 (HA:derives G (source_call P r n E a u)) (HB:derives G (source_call P r (Succ n) (lifted X) b v))
 (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (IA:derives G (at_code P J a)) (IB:derives G (at_code P J b))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (RD:derives G (rooted P (Succ n) (lifted D)))
 (HD:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (range_bound P)) (slot EnvShift) [F;D]))
 (BS:derives G (Le (binary (tag (binder_node lam)) c d) (range_bound P)))
 (SC:derives G (shifted P k a c)) (SD:derives G (shifted P (Succ k) b d)) :
 derives G (target_call P r n F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) u v)).
Proof.
 pose proof (core_conditions G P J HM) as HC.
 pose proof (transport_conditions G P HC) as HN.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P n F HC HR) as BF.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P (Succ n) (lifted D) HC RD) as BD.
 pose proof (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 2 HC HB) as BX.
 pose proof (ArithmeticWorkerConstructionBounds.successor_bound G P n HC (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF)) as BN.
 assert (BK:derives G (Le (Succ k) (range_bound P))) by (eapply transitive;[apply successor_monotone;exact HK|exact BN]).
 assert (IL:derives G (inserted P J (Succ k) (lifted X) (lifted D))).
 { eapply ArithmeticEnvironmentInsertionLift.same_table;
   [exact (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) HN)|
    exact (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) HN)|exact (insert_model G P J HM)|
    apply reflexive|exact BK|exact BX|exact BD|exact HI|
    exact (ArithmeticWorkerConstructionOperations.export_source G P EnvShift _ HC HX)|exact HD]. }
 pose proof (use_at G P J a r n E u k F c HM IA HA HK HR HI SC (ArithmeticWorkerConstructionBounds.first_child G P (tag (binder_node lam)) c d BS)) as CA.
 pose proof (use_at G P J b r (Succ n) (lifted X) v (Succ k) (lifted D) d HM IB HB (successor_monotone G k n HK) RD IL SD (ArithmeticWorkerConstructionBounds.second_child G P (tag (binder_node lam)) c d BS)) as CB.
 pose proof (ArithmeticWorkerConstructionOperations.export_destination G P EnvShift _ HC HD) as CD.
 pose proof (ArithmeticInputReplacementLeaves.head_bound G P J r n E _ _ F _ HM HF BF BS) as BH.
 destruct lam;cbn [binder_node tag] in *;
 [eapply ArithmeticHereditaryConstructors.replace_lambda|eapply ArithmeticHereditaryConstructors.replace_product];
 first [exact (destination_model G P HC)|exact CA|exact CD|exact CB|exact BH].
Defined.
Definition binder_children G P J lam r n E X a b u v k F c d
 (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (binary (tag (binder_node lam)) a b) (binary (tag (binder_node lam)) u v)))
 (HA:derives G (source_call P r n E a u)) (HB:derives G (source_call P r (Succ n) (lifted X) b v))
 (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (IA:derives G (at_code P J a)) (IB:derives G (at_code P J b))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (BS:derives G (Le (binary (tag (binder_node lam)) c d) (range_bound P)))
 (SC:derives G (shifted P k a c)) (SD:derives G (shifted P (Succ k) b d)) :
 derives G (target_call P r n F (binary (tag (binder_node lam)) c d) (binary (tag (binder_node lam)) u v)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite source_call_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite source_call_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHA.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite source_call_rename in PHB;cbn [map rename_term] in PHB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HX) as PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHX.
 pose proof (renaming _ _ Datatypes.S IA) as PIA;rewrite at_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (renaming _ _ Datatypes.S IB) as PIB;rewrite at_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIB.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite inserted_rename in PHI;cbn [map rename_term] in PHI;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHI.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (renaming _ _ Datatypes.S SC) as PSC;rewrite shifted_rename in PSC;cbn [map rename_term] in PSC;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PSC.
 pose proof (renaming _ _ Datatypes.S SD) as PSD;rewrite shifted_rename in PSD;cbn [map rename_term] in PSD;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PSD.
 pose proof (core_conditions G P J HM) as HC.
 eapply ex_elim;[exact (ArithmeticWorkerConstructionOperations.state_next G P n F HC (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF) HR)|].
 unfold shift_formula;rewrite target_call_rename;cbn [rename_term];rewrite !binary_rename.
 eapply binder_parts;
 [apply under;exact PHM|apply under;exact PHF|apply under;exact PHA|apply under;exact PHB|
  apply under;exact PHX|apply under;exact PIA|apply under;exact PIB|apply under;exact PHK|
  apply under;exact PHR|apply under;exact PHI|eapply and_right;eapply and_right;apply here| |
  apply under;exact PBS|apply under;exact PSC|apply under;exact PSD].
 eapply ArithmeticWorkerConstructionOperations.export_lift;[eapply core_conditions;apply under;exact PHM|eapply and_left;eapply and_right;apply here].
Defined.
Definition binder G P J lam r n E X a b u v k F s
 (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (binary (tag (binder_node lam)) a b) (binary (tag (binder_node lam)) u v)))
 (HA:derives G (source_call P r n E a u)) (HB:derives G (source_call P r (Succ n) (lifted X) b v))
 (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (IA:derives G (at_code P J a)) (IB:derives G (at_code P J b))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (BS:derives G (Le s (range_bound P)))
 (HS:derives G (shifted P k (binary (tag (binder_node lam)) a b) s)) :
 derives G (target_call P r n F s (binary (tag (binder_node lam)) u v)).
Proof.
 pose proof (push 2 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (push 2 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (push 2 (range_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite source_call_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHA.
 pose proof (push 2 (range_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite source_call_rename in PHB;cbn [map rename_term] in PHB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHB.
 pose proof (push 2 (range_bound P) G _ HX) as PHX;unfold raise in PHX;rewrite fact_rename in PHX;cbn [map rename_term] in PHX;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHX.
 pose proof (push 2 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite at_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (push 2 (range_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite at_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIB.
 pose proof (push 2 (range_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (push 2 (range_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHR.
 pose proof (push 2 (range_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI;cbn [map rename_term] in PHI;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHI.
 pose proof (push 2 (range_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (ArithmeticWorkerConstructionInputs.view G SameCutoff P (binder_node lam) k a b s (core_conditions G P J HM) BS HS) as HV.
 unfold ArithmeticWorkerConstructionInputs.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite target_call_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticInputReplacementLeaves.input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply binder_children;
 [apply under;exact PHM|apply under;exact PHF|apply under;exact PHA|apply under;exact PHB|
  apply under;exact PHX|apply under;exact PIA|apply under;exact PIB|apply under;exact PHK|
  apply under;exact PHR|apply under;exact PHI| |eapply and_left;eapply and_right;apply here|].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBS].
 - match goal with |-derives (?A::?C) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as HD end.
   destruct lam;exact HD.
Defined.
Definition application_children G P J r n E a b u v w k F c d
 (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (binary TApp a b) u))
 (HA:derives G (source_call P r n E a v)) (HB:derives G (source_call P r n E b w))
 (HC:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;v;w;u]))
 (IA:derives G (at_code P J a)) (IB:derives G (at_code P J b))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (BS:derives G (Le (binary TApp c d) (range_bound P)))
 (SC:derives G (shifted P k a c)) (SD:derives G (shifted P k b d)) :
 derives G (target_call P r n F (binary TApp c d) u).
Proof.
 pose proof (core_conditions G P J HM) as HM0.
 eapply ArithmeticHereditaryConstructors.replace_application;
 [exact (destination_model G P HM0)| | | |].
 - exact (use_at G P J a r n E v k F c HM IA HA HK HR HI SC (ArithmeticWorkerConstructionBounds.first_child G P TApp c d BS)).
 - exact (use_at G P J b r n E w k F d HM IB HB HK HR HI SD (ArithmeticWorkerConstructionBounds.second_child G P TApp c d BS)).
 - exact (ArithmeticWorkerConstructionOperations.export_destination G P Apply _ HM0 (ArithmeticWorkerConstructionOperations.export_source G P Apply _ HM0 HC)).
 - exact (ArithmeticInputReplacementLeaves.head_bound G P J r n E _ _ F _ HM HF (ArithmeticWorkerConstructionOperations.state_bound G P n F HM0 HR) BS).
Defined.
Definition application G P J r n E a b u v w k F s
 (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (binary TApp a b) u))
 (HA:derives G (source_call P r n E a v)) (HB:derives G (source_call P r n E b w))
 (HC:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;v;w;u]))
 (IA:derives G (at_code P J a)) (IB:derives G (at_code P J b))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (BS:derives G (Le s (range_bound P))) (HS:derives G (shifted P k (binary TApp a b) s)) :
 derives G (target_call P r n F s u).
Proof.
 pose proof (push 2 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (push 2 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (push 2 (range_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite source_call_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHA.
 pose proof (push 2 (range_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite source_call_rename in PHB;cbn [map rename_term] in PHB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHB.
 pose proof (push 2 (range_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite fact_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHC.
 pose proof (push 2 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite at_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIA.
 pose proof (push 2 (range_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite at_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PIB.
 pose proof (push 2 (range_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (push 2 (range_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHR.
 pose proof (push 2 (range_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI;cbn [map rename_term] in PHI;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PHI.
 pose proof (push 2 (range_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?lifted_rename,?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (ArithmeticWorkerConstructionInputs.view G SameCutoff P AppNode k a b s (core_conditions G P J HM) BS HS) as HV.
 unfold ArithmeticWorkerConstructionInputs.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite target_call_rename.
 eapply ArithmeticInputReplacementLeaves.input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply application_children;
 [apply under;exact PHM|apply under;exact PHF|apply under;exact PHA|apply under;exact PHB|
  apply under;exact PHC|apply under;exact PIA|apply under;exact PIB|apply under;exact PHK|
  apply under;exact PHR|apply under;exact PHI| |eapply and_left;eapply and_right;apply here|
  eapply and_right;eapply and_right;apply here].
 eapply left_equality;[eapply and_left;apply here|apply under;exact PBS].
Defined.
End ArithmeticInputReplacementNodes.
Print Assumptions ArithmeticInputReplacementNodes.binder.
Print Assumptions ArithmeticInputReplacementNodes.application.
