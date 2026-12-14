(** Substitution constructs its actual Push-zero root, derives alignment,
    then applies the recursive replacement construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticFactTransport ArithmeticHereditaryNormalOperations ArithmeticHereditaryNaturalitySetup ArithmeticPushAlignment ArithmeticSingleEnvironmentSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWorkerEnvironmentState ArithmeticWorkerTransportBeta ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionUse ArithmeticWorkerConstructionInvariant.
Module ArithmeticWorkerConstructionSubstitution.
Import ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Definition with_root G P r n E t u v k s z F
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v]))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E]))
 (IH:derives G (replace_result P r n E t v)) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BS:derives G (Le s (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SI:derives G (shifted P (Succ k) t s)) (SU:derives G (shifted P k u z))
 (HP:derives G (fact (ArithmeticIteratedEnvironmentSetup.source_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))) (slot Push) [Zero;Succ n;z;F]))
 (HS:derives G (fact (ArithmeticIteratedEnvironmentSetup.source_table (lifts P)) (Succ (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))) (slot EnvScope) [Succ n;Succ (Succ n);F])) :
 derives G (substitution_witness P r Zero (Succ n) s z k v).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.push_normal G (source P) Zero n u E (source_conditions G P HM) NU OP) as NE0.
 assert (NE:derives G (source_environment P n E)).
 { eapply ArithmeticFactTransport.transport;[|exact NE0];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]]. }
 pose proof (ArithmeticWorkerEnvironmentState.seed G (lifts P) n (Succ n) (Succ (Succ n)) F (lift_conditions G P HM) HS) as RF.
 pose proof (ArithmeticWorkerConstructionOperations.export_root G P Push _ HM HP) as TP.
 pose proof (ArithmeticPushAlignment.at_zero G (ArithmeticHereditaryNaturalitySetup.base (transport P)) k n u z E F
 (ArithmeticHereditaryNaturalitySetup.alignment_conditions G (transport P) (transport_conditions G P HM))
 (ArithmeticHereditaryNaturalitySetup.zero_guard G (transport P) (transport_conditions G P HM)) HK SU
 (ArithmeticWorkerConstructionOperations.export_source G P Push _ HM OP) TP) as HE.
 assert (BK:derives G (Le k (range_bound P))) by (eapply transitive;[exact HK|exact (source_field G P SubstituteForm _ 2 HM HF)]).
 pose proof (ArithmeticWorkerConstructionUse.replacement G NextCutoff P r n E t v k F s IH NE BK
 (ArithmeticWorkerConstructionOperations.state_bound G P n F HM RF) BS HK RF HE SI) as IR.
 eapply ArithmeticWorkerTransportBeta.from_replacement;
 [exact (destination_model G P HM)|exact (substitution_cover G P HM)|exact (source_field G P SubstituteForm _ 0 HM HF)|exact (successor_bound G P n HM (ArithmeticWorkerConstructionOperations.source_field G P SubstituteForm _ 2 HF))|exact BS|exact BZ|exact (ArithmeticWorkerConstructionOperations.export_destination G P Push _ HM TP)|exact IR].
Defined.
Definition at_zero G P r n E t u v k s z
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v]))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E]))
 (IH:derives G (replace_result P r n E t v)) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BS:derives G (Le s (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SI:derives G (shifted P (Succ k) t s)) (SU:derives G (shifted P k u z))
 : derives G (substitution_witness P r Zero (Succ n) s z k v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?range_bound_rename,?worker_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?range_bound_rename,?worker_bound_rename in PHF.
 pose proof (renaming _ _ Datatypes.S OP) as POP;rewrite fact_rename in POP;cbn [map rename_term] in POP;rewrite ?range_bound_rename,?worker_bound_rename in POP.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite replace_result_rename in PIH;cbn [map rename_term] in PIH;rewrite ?range_bound_rename,?worker_bound_rename in PIH.
 pose proof (renaming _ _ Datatypes.S NU) as PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?range_bound_rename,?worker_bound_rename in PNU.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?range_bound_rename,?worker_bound_rename in PHK.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?range_bound_rename,?worker_bound_rename in PBS.
 pose proof (renaming _ _ Datatypes.S BZ) as PBZ;cbn [rename_formula] in PBZ;cbn [map rename_term] in PBZ;rewrite ?range_bound_rename,?worker_bound_rename in PBZ.
 pose proof (renaming _ _ Datatypes.S SI) as PSI;rewrite shifted_rename in PSI;cbn [map rename_term] in PSI;rewrite ?range_bound_rename,?worker_bound_rename in PSI.
 pose proof (renaming _ _ Datatypes.S SU) as PSU;rewrite shifted_rename in PSU;cbn [map rename_term] in PSU;rewrite ?range_bound_rename,?worker_bound_rename in PSU.
 eapply ex_elim;[exact (ArithmeticWorkerConstructionOperations.construct_root G P n k u z HM HK NU SU)|].
 unfold shift_formula;rewrite substitution_witness_rename;cbn [rename_term].
 eapply with_root.
 - apply under;exact PHM.
 - apply under;exact PHF.
 - apply under;exact POP.
 - apply under;exact PIH.
 - apply under;exact PNU.
 - apply under;exact PHK.
 - apply under;exact PBS.
 - apply under;exact PBZ.
 - apply under;exact PSI.
 - apply under;exact PSU.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G P r m n E t u v k s z (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v]))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (IH:derives G (replace_result P r (Add m n) E t v)) (NU:derives G (normal P n u))
 (HZ:derives G (Eq m Zero)) (HK:derives G (Le k n)) (BS:derives G (Le s (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SI:derives G (shifted P (Succ k) t s)) (SU:derives G (shifted P k u z)) : derives G (substitution_witness P r Zero (Succ n) s z k v).
Proof.
 assert (EN:derives G (Eq (Add m n) n)) by (eapply transitivity;[apply addition;[exact HZ|apply eq_reflexivity]|apply ArithmeticAdditionOrder.left_zero]).
 eapply at_zero;[exact HM| | | |exact NU|exact HK|exact BS|exact BZ|exact SI|exact SU].
 - eapply ArithmeticFactTransport.transport;[|exact HF];split;[apply eq_reflexivity|split;[exact HZ|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact OP];split;[exact HZ|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - exact (ArithmeticWorkerConstructionInvariant.replace_result_equal G P r (Add m n) E t v r n E t v (eq_reflexivity G r) EN (eq_reflexivity G E) (eq_reflexivity G t) (eq_reflexivity G v) IH).
Defined.
End ArithmeticWorkerConstructionSubstitution.
Print Assumptions ArithmeticWorkerConstructionSubstitution.construct.
