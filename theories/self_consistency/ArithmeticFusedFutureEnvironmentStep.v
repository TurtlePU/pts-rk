(** Move a successful rank-one classifier call to a shifted simultaneous
    environment, returning to the same compact worker at each binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier ArithmeticFactTransport ArithmeticShiftFunctionality
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentCoherence ArithmeticOffsetShiftCoherenceSetup
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionMode ArithmeticWorkerConstruction
 ArithmeticWorkerTransportSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSeed
 ArithmeticWorkerEnvironmentState ArithmeticTypedEnvironmentRoots ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticEnvironmentMapSetup
 ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShift ArithmeticFusedRankOneReplaySyntax ArithmeticFusedRankOneReentry
 ArithmeticUniformRawReplacement ArithmeticFusedZeroReentry.
Module ArithmeticFusedFutureEnvironmentStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation T:=ArithmeticWorkerConstructionSetup.transport.
Local Abbreviation dest:=ArithmeticWorkerConstructionSetup.destination_bound.
Local Abbreviation Hs:=ArithmeticHereditaryNaturalitySetup.completion_bound.
Local Abbreviation Ht:=ArithmeticHereditaryNaturalitySetup.completion_table.
Local Abbreviation lw:=ArithmeticOffsetEnvironmentSetup.target_bound.
Local Abbreviation ls:=ArithmeticOffsetEnvironmentSetup.completion_bound.
Local Abbreviation lt:=ArithmeticOffsetEnvironmentSetup.target_table.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.completion_table.
Local Abbreviation ccond:=ArithmeticWorkerConstructionSetup.conditions.
Local Abbreviation lcond:=ArithmeticOffsetEnvironmentSetup.conditions.
Local Abbreviation mapenv:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation normalenv:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation op:=ArithmeticHereditaryProgram.operation.
Local Abbreviation eshift Q E F:=(ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Local Abbreviation raw Q z y:=(ArithmeticCheckerFacts.fact (syntax_table Q) (Succ (syntax_bound Q)) Shift [Zero;z;y]).
Local Abbreviation sc Q k t:=(ArithmeticCheckerFacts.fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [k;t]).
Local Abbreviation one:=(Succ Zero).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition fixed P L J m:=And (ccond P) (And (lcond L) (And (ArithmeticOffsetEnvironmentCoherenceSyntax.cover L)
 (And (Le (lw L) (worker_bound (K P))) (And (Le (ls L) (syntax_bound (K P)))
 (And (ArithmeticFusedRankOneReplaySyntax.room J (K P) m) (And (Le (normal_bound (K P)) (normal_bound J))
 (And (Le (entry_bound (K P)) (entry_bound J)) (And (Le (dest P) (worker_bound J)) (Le (Hs (T P)) (syntax_bound J)))))))))).
Lemma fixed_ren P L J m f:rename_formula f (fixed P L J m)=fixed
 (ArithmeticWorkerConstructionSetup.rename_parameters f P) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
 (rename_parameters f J) (rename_term f m).
Proof. unfold fixed;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,
 ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,
 ArithmeticFusedRankOneReplaySyntax.room_ren;reflexivity. Qed.
Definition step_shift G P L J m d E F H (M:derives G (fixed P L J m))
 (F0:derives G (mapenv L d E F)) (F1:derives G (mapenv L (Succ d) E H)):derives G (eshift (K P) F H).
Proof.
 assert (MP:derives G (ccond P)) by (get M).
 assert (ML:derives G (lcond L)) by (get M).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MK.
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (lw L) (worker_bound (K P)) (ls L) (syntax_bound (K P)) (lr L) (syntax_table (K P)) (lt L) (worker_table (K P)) ArithmeticHereditaryProgram.EnvShift [F;H]);
 [get M|get M|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ (ArithmeticOffsetEnvironmentSetup.coherence _ _ ML))|exact (original_model _ _ MK)|
 exact (ArithmeticOffsetEnvironmentSetup.target_model _ _ ML)|exact (worker_model _ _ MK)|eapply ArithmeticOffsetEnvironmentCoherence.adjacent;[exact ML|get M|exact F0|exact F1]].
Defined.
Definition new_normal G Z n k F H (M:derives G (conditions Z)) (NS:derives G (scoped Z (Succ n) k H))
 (NE:derives G (normalenv Z n F)) (SH:derives G (eshift Z F H)):derives G (normalenv Z (Succ n) H).
Proof.
 eapply ArithmeticNormalEnvironmentShift.shift_normal;[exact (original_model _ _ M)|exact (normal_model _ _ M)|exact (entry_model _ _ M)|exact (worker_model _ _ M)| |exact NE|exact SH].
 eapply ArithmeticNormalEnvironmentBounds.lower;[exact (capacities _ _ M)|]. eapply transitive with (t:=worker_bound Z);[|apply ArithmeticAdditionCancellation.extend_right].
 apply ArithmeticCallBounds.forget_successor,ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Succ n;k;H] 0 NS).
Defined.
Definition root G P n p k H (M:derives G (ccond P)) (S:derives G (scoped (K P) p k H)):
 derives G (ArithmeticWorkerConstructionSyntax.rooted P n H).
Proof.
 eapply (ArithmeticWorkerEnvironmentState.seed G (ArithmeticWorkerConstructionSetup.lifts P) n p k H);[exact (ArithmeticWorkerConstructionSetup.lift_conditions _ _ M)|].
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticHereditaryProgram.EnvScope [p;k;H]
 (ArithmeticTypedEnvironmentRoots.worker_cover _ _ M) (ArithmeticTypedEnvironmentRoots.syntax_cover _ _ M)
 (original_model _ _ (ArithmeticWorkerConstructionSetup.source_conditions _ _ M)) (ArithmeticWorkerConstructionOperations.root_original_model _ _ M)
 (worker_model _ _ (ArithmeticWorkerConstructionSetup.source_conditions _ _ M)) (ArithmeticWorkerConstructionOperations.root_source_model _ _ M) S).
Defined.
Definition shifted_call G P r n k F H t y (M:derives G (ccond P)) (R:derives G (replaced (K P) r n F t y))
 (NE:derives G (normalenv (K P) n F)) (S:derives G (scoped (K P) (Succ n) k H)) (SH:derives G (eshift (K P) F H)):
 derives G (ArithmeticWorkerConstructionSyntax.replace_witness P r (Succ n) Zero H t y).
Proof.
 eapply (ArithmeticWorkerConstruction.replace G ArithmeticWorkerConstructionMode.Mapped P r n F t y Zero H t);
 [exact M|exact R|exact NE|apply zero|exact (root G P n _ k H M S)| | |apply eq_reflexivity].
 - eapply ArithmeticEnvironmentMapSeed.from_shift;[exact (ArithmeticHereditaryNaturalitySetup.map_conditions _ _ (ArithmeticWorkerConstructionSetup.transport_conditions _ _ M))|].
   exact (ArithmeticWorkerConstructionOperations.export_source _ P ArithmeticHereditaryProgram.EnvShift [F;H] M SH).
 - eapply transitive with (t:=worker_bound (K P));[exact (ArithmeticWorkerConstructionOperations.source_field _ P ArithmeticHereditaryProgram.Replace [r;n;F;t;y] 3 R)|exact (ArithmeticWorkerConstructionOperations.source_worker_cover _ _ M)].
Defined.
Definition at_output G P J r n F t y z (M:derives G (ccond P)) (MJ:derives G (conditions J))
 (CS:derives G (Le (Hs (T P)) (syntax_bound J))) (CW:derives G (Le (dest P) (worker_bound J)))
 (R:derives G (ArithmeticWorkerConstructionSyntax.replace_witness P r n Zero F t y)) (Z:derives G (raw J y z)):
 derives G (replaced J r n F t z).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MJ) as PJ;rewrite conditions_rename in PJ.
 pose proof (renaming _ _ Datatypes.S Z) as PZ;rewrite ArithmeticCheckerFacts.fact_rename in PZ.
 pose proof (renaming _ _ Datatypes.S CS) as PS;cbn [rename_formula] in PS.
 pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW.
 eapply ex_elim;[exact R|]. unfold shift_formula;rewrite replaced_rename.
 pose (P':=ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S P).
 pose (J':=rename_parameters Datatypes.S J).
 match goal with |-derives ?G' _=>
 assert (MP:derives G' (ccond P')) by (apply under;exact PM);
 assert (MM:derives G' (conditions J')) by (apply under;exact PJ);
 pose proof (ArithmeticHereditaryNaturalitySetup.completion_model _ _ (ArithmeticWorkerConstructionSetup.transport_conditions _ _ MP)) as MC;
 assert (Z':derives G' (raw J' (shift_term y) (shift_term z))) by (apply under;exact PZ);
 assert (SH:derives G' (raw J' (shift_term y) (Var 0))) by
 (eapply ArithmeticModelCarrier.original_fact;[apply under;exact PS|exact MC|exact (original_model _ _ MM)|eapply and_right;eapply and_right;apply here]);
 pose proof (ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (original_model _ _ MM) SH Z') as EQ;
 assert (RU:derives G' (replaced J' (shift_term r) (shift_term n) (shift_term F) (shift_term t) (Var 0))) by
 (eapply (ArithmeticHereditaryCarrier.two_model_fact G' (dest P') (worker_bound J') (Hs (T P')) (syntax_bound J') (Ht (T P')) (syntax_table J') (ArithmeticWorkerConstructionSetup.destination_table P') (worker_table J') ArithmeticHereditaryProgram.Replace [shift_term r;shift_term n;shift_term F;shift_term t;Var 0]);
 [apply under;exact PW|apply under;exact PS|exact MC|exact (original_model _ _ MM)|exact (ArithmeticWorkerConstructionSetup.destination_model _ _ MP)|exact (worker_model _ _ MM)|eapply and_left;eapply and_right;apply here]);
 eapply ArithmeticFactTransport.transport;[|exact RU];do 4 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt] end.
Defined.
Definition restore G P L J m d n k E F H t y z (M:derives G (fixed P L J m)) (F0:derives G (mapenv L d E F)) (F1:derives G (mapenv L (Succ d) E H))
 (R:derives G (replaced (K P) one n F t y)) (NE:derives G (normalenv (K P) n F)) (S:derives G (scoped (K P) (Succ n) k H))
 (Z:derives G (raw J y z)) (ST:derives G (sc J k t)) (BN:derives G (Le (Succ n) m)) (BK:derives G (Le k m)) (BH:derives G (Le H m)) (BT:derives G (Le t m)):
 derives G (And (normalenv (K P) (Succ n) H) (replaced (K P) one (Succ n) H t z)).
Proof.
 assert (MP:derives G (ccond P)) by (get M). pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MK.
 assert (MN:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K P) m)) by (get M).
 assert (MJ:derives G (conditions J)) by (get MN).
 pose proof (step_shift _ _ _ _ _ _ _ _ _ M F0 F1) as SH.
 pose proof (new_normal _ _ _ _ _ _ MK S NE SH) as NX. apply and_intro;[exact NX|].
 eapply (ArithmeticFusedRankOneReentry.recover _ J (K P) m (Succ n) k H t z);[exact MN|exact BN|exact BK|exact BH|exact BT| | |exact ST|].
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (K P) J ArithmeticHereditaryProgram.EnvScope);[exact MK|exact MJ|get MN|get MN|exact S].
 - eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact MK|exact MJ|get MN|get M|get M|exact NX].
 - eapply (at_output _ P J one (Succ n) H t y z);[exact MP|exact MJ|get M|get M|exact (shifted_call _ P one n k F H t y MP R NE S SH)|exact Z].
Defined.
(** The same shift construction also handles rank zero. Only its compact
    replay reserve changes; the mapped environment and lookup are shared. *)
Definition restore_zero_shift G P L J m b n k F H t y z (M:derives G (fixed P L J m))
 (C:derives G (ArithmeticFusedZeroReentry.reserve (K P) b))
 (SH:derives G (eshift (K P) F H))
 (R:derives G (replaced (K P) Zero n F t y)) (NE:derives G (normalenv (K P) n F))
 (S:derives G (scoped (K P) (Succ n) k H)) (Z:derives G (raw J y z))
 (ST:derives G (sc J k t)) (BN:derives G (Le (Succ n) b)) (BK:derives G (Le k b))
 (BH:derives G (Le H b)) (BT:derives G (Le t b)):
 derives G (And (normalenv (K P) (Succ n) H) (replaced (K P) Zero (Succ n) H t z)).
Proof.
 assert (MP:derives G (ccond P)) by (get M).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MP) as MK.
 assert (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K P) m)) by (get M).
 assert (MJ:derives G (conditions J)) by (get ROOM).
 pose proof (new_normal _ _ _ _ _ _ MK S NE SH) as NX.
 assert (SJ:derives G (scoped J (Succ n) k H)) by
 (eapply (ArithmeticTypedDestinationCarriers.worker _ (K P) J ArithmeticHereditaryProgram.EnvScope);[exact MK|exact MJ|get ROOM|get ROOM|exact S]).
 assert (NJ:derives G (normalenv J (Succ n) H)) by
 (eapply ArithmeticTypedDestinationCarriers.normal_environment;[exact MK|exact MJ|get ROOM|get M|get M|exact NX]).
 apply and_intro;[exact NX|].
 eapply (ArithmeticFusedZeroReentry.recover _ J (K P) b (Succ n) k H t z).
 unfold ArithmeticFusedZeroReentry.inputs;apply and_intro;[exact MJ|apply and_intro;[exact MK|apply and_intro]].
 - unfold ArithmeticUniformRawReplacement.inputs;do 7 (apply and_intro;[first [exact (original_model _ _ MJ)|exact (worker_model _ _ MJ)|assumption]|]);exact BT.
 - apply and_intro.
   + eapply (at_output _ P J Zero (Succ n) H t y z);[exact MP|exact MJ|get M|get M|exact (shifted_call _ P Zero n k F H t y MP R NE S SH)|exact Z].
   + apply and_intro;[exact NJ|apply and_intro;[exact C|apply and_intro;get ROOM]].
Defined.
Definition restore_zero G P L J m d n k E F H t y z (M:derives G (fixed P L J m))
 (C:derives G (ArithmeticFusedZeroReentry.reserve (K P) m))
 (F0:derives G (mapenv L d E F)) (F1:derives G (mapenv L (Succ d) E H))
 (R:derives G (replaced (K P) Zero n F t y)) (NE:derives G (normalenv (K P) n F))
 (S:derives G (scoped (K P) (Succ n) k H)) (Z:derives G (raw J y z))
 (ST:derives G (sc J k t)) (BN:derives G (Le (Succ n) m)) (BK:derives G (Le k m))
 (BH:derives G (Le H m)) (BT:derives G (Le t m)):
 derives G (And (normalenv (K P) (Succ n) H) (replaced (K P) Zero (Succ n) H t z)).
Proof.
 exact (restore_zero_shift G P L J m m n k F H t y z M C (step_shift _ P L J m d E F H M F0 F1)
 R NE S Z ST BN BK BH BT).
Defined.
End ArithmeticFusedFutureEnvironmentStep.
Print Assumptions ArithmeticFusedFutureEnvironmentStep.shifted_call.
Print Assumptions ArithmeticFusedFutureEnvironmentStep.restore.
Print Assumptions ArithmeticFusedFutureEnvironmentStep.restore_zero.
Print Assumptions ArithmeticFusedFutureEnvironmentStep.restore_zero_shift.
