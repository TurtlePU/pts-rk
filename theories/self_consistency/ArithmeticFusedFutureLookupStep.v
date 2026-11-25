(** Lookup at a shifted simultaneous environment returns the original
    shifted image in the same compact observer. Its output size follows
    from membership in the shifted environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticEnvironmentMapSeed ArithmeticEnvironmentMapSetup
 ArithmeticMappedLookupSyntax ArithmeticMappedLookup ArithmeticModelCarrier ArithmeticShiftFunctionality ArithmeticFactTransport ArithmeticEnvironmentLookupReconstruction.
Module ArithmeticFusedFutureLookupStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation T:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation base:=ArithmeticHereditaryNaturalitySetup.base.
Local Abbreviation ht:=ArithmeticHereditaryNaturalitySetup.lookup_table.
Local Abbreviation hb:=ArithmeticHereditaryNaturalitySetup.lookup_bound.
Local Abbreviation ccond:=ArithmeticWorkerConstructionSetup.conditions.
Local Abbreviation gt:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation get_head E i z:=(ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;z]).
Local Abbreviation eshift Q E H:=(ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [E;H]).
Local Abbreviation raw Q u v:=(ArithmeticCheckerFacts.fact (syntax_table Q) (Succ (syntax_bound Q)) Shift [Zero;u;v]).
Definition restore G P J m E H i u v (M:derives G (ccond P)) (MJ:derives G (conditions J))
 (C:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (T P)) (syntax_bound J)))
 (B:derives G (Le (get_head m m m) (worker_bound (K P)))) (BH:derives G (Le H m)) (BI:derives G (Le i m))
 (E0:derives G (gt (K P) E i u)) (SH:derives G (eshift (K P) E H)) (Z:derives G (raw J u v)):derives G (gt (K P) H i v).
Proof.
 pose proof (ArithmeticWorkerConstructionSetup.transport_conditions _ _ M) as MT.
 pose proof (ArithmeticHereditaryNaturalitySetup.map_conditions _ _ MT) as MM.
 assert (MH:derives G (ArithmeticHereditaryNaturalitySetup.mapped (T P) Zero E H)).
 { eapply ArithmeticEnvironmentMapSeed.from_shift;[exact MM|exact (ArithmeticWorkerConstructionOperations.export_source _ P ArithmeticHereditaryProgram.EnvShift [E;H] M SH)]. }
 pose proof (ArithmeticMappedLookup.lookup_transport G (base (T P)) (hb (T P)) (ht (T P)) Zero E H i u MM
 (ArithmeticHereditaryNaturalitySetup.lookup_model _ _ MT) (ArithmeticHereditaryNaturalitySetup.lookup_capacity _ _ MT)
 (transitive G _ _ _ (ArithmeticWorkerConstructionOperations.source_field G P ArithmeticHereditaryProgram.EnvShift [E;H] 1 SH) (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ M))
 MH (ArithmeticWorkerConstructionOperations.export_source _ P ArithmeticHereditaryProgram.EnvGet [E;i;u] M E0)) as R.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MJ) as PJ;rewrite conditions_rename in PJ.
 pose proof (renaming _ _ Datatypes.S Z) as PZ;rewrite ArithmeticCheckerFacts.fact_rename in PZ.
 pose proof (renaming _ _ Datatypes.S C) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S BH) as PH;pose proof (renaming _ _ Datatypes.S BI) as PI.
 pose proof (renaming _ _ Datatypes.S B) as PB;unfold get_head,ArithmeticHereditaryProgram.query in PB;cbn [rename_formula] in PB;rewrite ArithmeticCallSyntax.invoke_rename in PB.
 eapply ex_elim;[exact R|]. unfold shift_formula;rewrite get_rename.
 pose (P':=ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S P). pose (J':=rename_parameters Datatypes.S J).
 match goal with |-derives ?G' _=>
 assert (MP:derives G' (ccond P')) by (apply under;exact PM);
 pose proof (ArithmeticWorkerConstructionSetup.transport_conditions _ _ MP) as TR;
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MK;
 pose proof (ArithmeticHereditaryNaturalitySetup.lookup_model _ _ TR) as LM;
 assert (LJ:derives G' (conditions J')) by (apply under;exact PJ);
 assert (GL:derives G' (ArithmeticHereditaryFacts.fact (ht (T P')) (Succ (hb (T P'))) ArithmeticHereditaryProgram.EnvGet [shift_term H;shift_term i;Var 0])) by (eapply and_left;eapply and_right;apply here);
 assert (SH':derives G' (raw J' (shift_term u) (Var 0))) by (eapply ArithmeticModelCarrier.original_fact;[apply under;exact PC|exact (ArithmeticHereditaryNaturalitySetup.completion_model _ _ TR)|exact (original_model _ _ LJ)|eapply and_right;eapply and_right;apply here]);
 assert (Z':derives G' (raw J' (shift_term u) (shift_term v))) by (apply under;exact PZ);
 pose proof (ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (original_model _ _ LJ) SH' Z') as EQ;
 assert (BV:derives G' (Le (Var 0) (shift_term m))) by (eapply transitive with (t:=shift_term H);[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound _ _ _ _ _ (shift_term H) (shift_term i) (Var 0) LM GL)|apply under;exact PH]);
 assert (HB:derives G' (Le (get_head (shift_term H) (shift_term i) (Var 0)) (worker_bound (K P')))) by
 (eapply transitive with (t:=get_head (shift_term m) (shift_term m) (shift_term m));[unfold get_head,ArithmeticHereditaryProgram.query,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone|apply under;exact PH|apply under;exact PI]|apply under;exact PB]);
 pose proof (ArithmeticEnvironmentLookupReconstruction.reconstruct _ _ _ _ _ _ _ _ _ _ _ _ LM (worker_model _ _ MK) GL HB) as GR;
 eapply ArithmeticFactTransport.transport;[|exact GR];do 2 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt] end.
Defined.
End ArithmeticFusedFutureLookupStep.
Print Assumptions ArithmeticFusedFutureLookupStep.restore.
