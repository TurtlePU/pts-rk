(** Preserve every supported captured row under an actual target-only
    environment shift and rebase it at the actual next typed prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticModelCarrier ArithmeticPrefixTypingSupport ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers ArithmeticFusedClosureClassifierShift ArithmeticFusedClosurePrefixShift
 ArithmeticFusedClosureShiftModels ArithmeticFusedClosureShiftEnvironment ArithmeticFusedClosureBudget ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedSpineImages ArithmeticTypedShiftLambda ArithmeticEnvironmentLookupReconstruction ArithmeticFusedFutureEnvironmentStep
 ArithmeticScopeCarrier ArithmeticContextInsertionSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticPolynomialEnvironmentSyntax ArithmeticPolynomialShiftSyntax ArithmeticEnvironmentLookupShiftSyntax.
Module ArithmeticFusedClosureShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation raw:=ArithmeticOffsetSubstitutionSetup.raw_source_bound.
Local Abbreviation rt:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount.
Definition inputs O W L J S Q N m q k C n D A E F h c s I:=And
 (ArithmeticFusedClosureClassifierShift.inputs O W L J S Q m q k C n D E F)
 (And (ArithmeticFusedClosurePrefixShift.frame Q N (budget m) n D A h c s I)
 (Le (syntax_bound (K W)) (raw (sub Q)))).
Lemma inputs_ren O W L J S Q N m q k C n D A E F h c s I f:
 rename_formula f (inputs O W L J S Q N m q k C n D A E F h c s I)=inputs
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_parameters f N) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f E) (rename_term f F) (rename_term f h) (rename_term f c) (rename_term f s) (rename_term f I).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedClosureClassifierShift.inputs_ren,
 ArithmeticFusedClosurePrefixShift.frame_ren;reflexivity. Qed.
Definition witness S Q T m k C n D A F h I i B:=ArithmeticSupportedEnvironmentSyntax.witness
 S (reamount Q h I) T (budget m) Zero k C (Succ n) (ext D A) Zero (Succ n) (ext D A) F i B.
Lemma witness_ren S Q T m k C n D A F h I i B f:rename_formula f (witness S Q T m k C n D A F h I i B)=witness
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_parameters f T) (rename_term f m) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f A)
 (rename_term f F) (rename_term f h) (rename_term f I) (rename_term f i) (rename_term f B).
Proof. unfold witness;rewrite ArithmeticSupportedEnvironmentSyntax.witness_rename,ArithmeticTypingOffsetReamount.at_amount_rename,
 ArithmeticFusedAtomicAppendBudget.budget_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Section Row.
Context (G:list formula) (O:parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (L:ArithmeticOffsetEnvironmentSetup.parameters) (J:parameters) (S Q:ArithmeticTypingOffsetParameters.parameters)
 (N:parameters) (m q k C n D A E F h c s I:term)
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I)).
Let CI:=and_left _ _ _ IN.
Let FR:=and_left _ _ _ (and_right _ _ _ IN).
Let FX:=and_left _ _ _ CI.
Let MK:=ArithmeticWorkerConstructionSetup.source_conditions G W (and_left _ _ _ FX).
Definition point i B x V z Z (BI:derives G (Le (Succ i) k))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B))
 (GX:derives G (ArithmeticTypedEnvironmentSyntax.get (K W) E i x))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E B V))
 (SUP:derives G (ArithmeticPrefixTypingSupport.support Q (budget m) n D Zero n D x V))
 (GZ:derives G (ArithmeticTypedEnvironmentSyntax.get (K W) F i z))
 (SX:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Shift [Zero;x;z]))
 (SV:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Shift [Zero;V;Z])):
 derives G (witness S Q (K W) m k C n D A F h I i B).
Proof.
 pose proof (ArithmeticFusedClosureClassifierShift.replay G O W L J S Q m q k C n D E F CI i B V Z BI LK RV SV) as RZ.
 assert (BZ:derives G (Le z (budget m))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G
   (worker_bound (K W)) (syntax_table (K W)) (Succ (syntax_bound (K W))) (worker_table (K W)) F i z (worker_model G (K W) MK) GZ)|].
   exact (ArithmeticFusedClosureClassifierShift.environment_bound G O W L J S Q m q k C n D E F CI). }
 pose proof (and_left _ _ _ (and_right _ _ _ RZ)) as BV.
 assert (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q)) by (field (and_left _ _ _ FR)).
 pose proof (ArithmeticOffsetSubstitutionSetup.raw_source_model G (sub Q) (ArithmeticTypingOffsetModels.substitution_conditions G Q MQ)) as MR.
 assert (UX:derives G (ArithmeticTypingOffsetOrigin.shifted Q Zero x z)) by
 (exact (ArithmeticModelCarrier.original_fact G (syntax_bound (K W)) (raw (sub Q)) (syntax_table (K W)) (rt (sub Q))
 ArithmeticCheckerProgram.Shift [Zero;x;z] (and_right _ _ _ (and_right _ _ _ IN)) (original_model G (K W) MK) MR SX)).
 assert (UV:derives G (ArithmeticTypingOffsetOrigin.shifted Q Zero V Z)) by
 (exact (ArithmeticModelCarrier.original_fact G (syntax_bound (K W)) (raw (sub Q)) (syntax_table (K W)) (rt (sub Q))
 ArithmeticCheckerProgram.Shift [Zero;V;Z] (and_right _ _ _ (and_right _ _ _ IN)) (original_model G (K W) MK) MR SV)).
 pose proof (ArithmeticFusedClosurePrefixShift.row G Q N (budget m) n D A h c s I x V z Z OB OT FR SUP UX UV BZ BV) as SP.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field CI).
 pose proof (ArithmeticFusedSpineImages.use G (K W) k E i x ltac:(field (and_left _ _ _ HE)) BI GX) as NO.
 assert (NZ:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda z))).
 { apply imp_intro;eapply imp_elim;[apply under;exact NO|].
   eapply ArithmeticTypedShiftLambda.reflect;[apply original_model;apply under;exact MK|apply under;exact SX|apply here]. }
 unfold witness;eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro G S (reamount Q h I) (K W) (budget m) Zero k C
 (Succ n) (ext D A) Zero (Succ n) (ext D A) F i B z Z);[exact BZ|exact BV|].
 apply and_intro;[exact GZ|apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ RZ))|apply and_intro;[exact SP|]]].
 apply imp_intro,false_elim;eapply imp_elim;[apply under;exact NZ|apply here].
Defined.
End Row.
Definition value G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I))
 X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X)) i B x V z
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B))
 (GX:derives G (ArithmeticTypedEnvironmentSyntax.get (K W) E i x))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E B V))
 (SUP:derives G (ArithmeticPrefixTypingSupport.support Q (budget m) n D Zero n D x V))
 (GZ:derives G (ArithmeticTypedEnvironmentSyntax.get (K W) F i z))
 (SX:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Shift [Zero;x;z]))
 (BV:derives G (Le V (budget m))):derives G (witness S Q (K W) m k C n D A F h I i B).
Proof.
 pose proof (and_left _ _ _ IN) as CI.
 assert (BN:derives G (Le n (budget m))) by (apply ArithmeticCallBounds.forget_successor;field (and_left _ _ _ (and_right _ _ _ IN))).
 pose proof (ArithmeticFusedClosureShiftModels.value_shift G (K W) (budget m) X MX n V BN BV
 (ArithmeticFusedClosureClassifierShift.value_scope G O W L J S Q m q k C n D E F CI B V RV)) as EX.
 pose proof (renaming _ _ Datatypes.S IN) as PI;rewrite inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S BI) as PB.
 pose proof (renaming _ _ Datatypes.S LK) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (renaming _ _ Datatypes.S GX) as PG;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in PG.
 pose proof (renaming _ _ Datatypes.S RV) as PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PR.
 pose proof (renaming _ _ Datatypes.S SUP) as PP;rewrite ArithmeticPrefixTypingSupport.support_rename,ArithmeticFusedAtomicAppendBudget.budget_ren in PP.
 pose proof (renaming _ _ Datatypes.S GZ) as PZ;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in PZ.
 pose proof (renaming _ _ Datatypes.S SX) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite witness_ren.
 eapply (point _ (rename_parameters Datatypes.S O) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L) (rename_parameters Datatypes.S J)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (rename_parameters Datatypes.S N) (rename_term Datatypes.S m) (rename_term Datatypes.S q) (rename_term Datatypes.S k) (rename_term Datatypes.S C) (rename_term Datatypes.S n) (rename_term Datatypes.S D) (rename_term Datatypes.S A) (rename_term Datatypes.S E) (rename_term Datatypes.S F) (rename_term Datatypes.S h) (rename_term Datatypes.S c) (rename_term Datatypes.S s) (rename_term Datatypes.S I)
 (f_equal (rename_term Datatypes.S) OB) (f_equal (rename_term Datatypes.S) OT) (under _ _ _ PI)
 (shift_term i) (shift_term B) (shift_term x) (shift_term V) (shift_term z) (Var 0));
 [apply under;exact PB|apply under;exact PL|apply under;exact PG|apply under;exact PR|apply under;exact PP|
 apply under;exact PZ|apply under;exact PS|eapply and_left;eapply and_right;apply here].
Defined.
Definition image G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I))
 X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X)) i B x V
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B))
 (GX:derives G (ArithmeticTypedEnvironmentSyntax.get (K W) E i x))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E B V))
 (SUP:derives G (ArithmeticPrefixTypingSupport.support Q (budget m) n D Zero n D x V))
 (BX:derives G (Le x (budget m))) (BV:derives G (Le V (budget m))):
 derives G (witness S Q (K W) m k C n D A F h I i B).
Proof.
 pose proof (and_left _ _ _ IN) as CI.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field CI).
 assert (BQ:derives G (Le q m)) by (apply ArithmeticCallBounds.forget_successor;field CI).
 pose proof (ArithmeticFusedClosureBudget.bound G m q E BQ (and_left _ _ _ (and_left _ _ _ HE))) as BE.
 assert (II:derives G (Le i (budget m))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [C;i;B] 1 LK)|].
   eapply transitive;[field CI|apply ArithmeticFusedAtomicAppendBudget.original]. }
 pose proof (ArithmeticFusedClosureShiftModels.lookup_shift G (K W) (budget m) X MX E F i x BE II BX ltac:(field CI) GX) as EX.
 pose proof (renaming _ _ Datatypes.S IN) as PI;rewrite inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S MX) as PM;rewrite ArithmeticFusedClosureShiftModels.models_ren,ArithmeticFusedAtomicAppendBudget.budget_ren in PM.
 pose proof (renaming _ _ Datatypes.S BI) as PB.
 pose proof (renaming _ _ Datatypes.S LK) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (renaming _ _ Datatypes.S GX) as PG;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in PG.
 pose proof (renaming _ _ Datatypes.S RV) as PR;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PR.
 pose proof (renaming _ _ Datatypes.S SUP) as PP;rewrite ArithmeticPrefixTypingSupport.support_rename,ArithmeticFusedAtomicAppendBudget.budget_ren in PP.
 pose proof (renaming _ _ Datatypes.S BV) as PV;cbn [rename_formula] in PV;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in PV.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite witness_ren.
 eapply (value _ (rename_parameters Datatypes.S O) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L) (rename_parameters Datatypes.S J)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (rename_parameters Datatypes.S N) (rename_term Datatypes.S m) (rename_term Datatypes.S q) (rename_term Datatypes.S k) (rename_term Datatypes.S C) (rename_term Datatypes.S n) (rename_term Datatypes.S D) (rename_term Datatypes.S A) (rename_term Datatypes.S E) (rename_term Datatypes.S F) (rename_term Datatypes.S h) (rename_term Datatypes.S c) (rename_term Datatypes.S s) (rename_term Datatypes.S I)
 (f_equal (rename_term Datatypes.S) OB) (f_equal (rename_term Datatypes.S) OT) (under _ _ _ PI)
 (shift_term X) (under _ _ _ PM) (shift_term i) (shift_term B) (shift_term x) (shift_term V) (Var 0));
 [apply under;exact PB|apply under;exact PL|apply under;exact PG|apply under;exact PR|apply under;exact PP|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PV].
Defined.
Definition entry G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I))
 X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X)) i B
 (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B)):
 derives G (witness S Q (K W) m k C n D A F h I i B).
Proof.
 pose proof (and_left _ _ _ IN) as CI.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field CI).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ HE))) as ENV.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G O S Q (K W) (budget m) Zero k C n D Zero k C n D E i B
 (and_right _ _ _ (and_right _ _ _ ENV)) BI LK) as EX.
 pose proof (push 2 (budget m) G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 pose proof (push 2 (budget m) G _ MX) as PM;unfold raise in PM;rewrite ArithmeticFusedClosureShiftModels.models_ren,ArithmeticFusedAtomicAppendBudget.budget_ren in PM.
 pose proof (push 2 (budget m) G _ BI) as PB.
 pose proof (push 2 (budget m) G _ LK) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (ArithmeticClauseAssignments.variable_bound 2 (budget m) G 1 ltac:(lia)) as BX.
 pose proof (ArithmeticClauseAssignments.variable_bound 2 (budget m) G 0 ltac:(lia)) as BV.
 unfold up in BX,BV;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in BX,BV.
 eapply (eliminate 2 (budget m));[|exact EX];unfold raise;rewrite witness_ren.
 eapply (image _ (rename_parameters (fun i=>2+i) O) (ArithmeticWorkerConstructionSetup.rename_parameters (fun i=>2+i) W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters (fun i=>2+i) L) (rename_parameters (fun i=>2+i) J)
 (ArithmeticTypingOffsetParameters.rename_parameters (fun i=>2+i) S) (ArithmeticTypingOffsetParameters.rename_parameters (fun i=>2+i) Q)
 (rename_parameters (fun i=>2+i) N) (rename_term (fun i=>2+i) m) (rename_term (fun i=>2+i) q) (rename_term (fun i=>2+i) k) (rename_term (fun i=>2+i) C) (rename_term (fun i=>2+i) n) (rename_term (fun i=>2+i) D) (rename_term (fun i=>2+i) A) (rename_term (fun i=>2+i) E) (rename_term (fun i=>2+i) F) (rename_term (fun i=>2+i) h) (rename_term (fun i=>2+i) c) (rename_term (fun i=>2+i) s) (rename_term (fun i=>2+i) I)
 (f_equal (rename_term (fun i=>2+i)) OB) (f_equal (rename_term (fun i=>2+i)) OT) (under _ _ _ PI)
 (up 2 X) (under _ _ _ PM) (up 2 i) (up 2 B) (Var 1) (Var 0));
 [apply under;exact PB|apply under;exact PL|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
 eapply and_left;eapply and_right;eapply and_right;apply here|apply under;exact BX|apply under;exact BV].
Defined.
Definition entries G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I))
 X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X)):
 derives G (ArithmeticSupportedEnvironmentSyntax.entries O S (reamount Q h I) (K W) (budget m) Zero k C
 (Succ n) (ext D A) Zero k C (Succ n) (ext D A) F).
Proof.
 pose (B:=syntax_bound O).
 pose proof (push 2 B G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 pose proof (push 2 B G _ MX) as PM;unfold raise in PM;rewrite ArithmeticFusedClosureShiftModels.models_ren,ArithmeticFusedAtomicAppendBudget.budget_ren in PM.
 apply introduce,imp_intro,imp_intro.
 eapply (entry _ (rename_parameters (fun i=>2+i) O) (ArithmeticWorkerConstructionSetup.rename_parameters (fun i=>2+i) W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters (fun i=>2+i) L) (rename_parameters (fun i=>2+i) J)
 (ArithmeticTypingOffsetParameters.rename_parameters (fun i=>2+i) S) (ArithmeticTypingOffsetParameters.rename_parameters (fun i=>2+i) Q)
 (rename_parameters (fun i=>2+i) N) (rename_term (fun i=>2+i) m) (rename_term (fun i=>2+i) q) (rename_term (fun i=>2+i) k) (rename_term (fun i=>2+i) C) (rename_term (fun i=>2+i) n) (rename_term (fun i=>2+i) D) (rename_term (fun i=>2+i) A) (rename_term (fun i=>2+i) E) (rename_term (fun i=>2+i) F) (rename_term (fun i=>2+i) h) (rename_term (fun i=>2+i) c) (rename_term (fun i=>2+i) s) (rename_term (fun i=>2+i) I)
 (f_equal (rename_term (fun i=>2+i)) OB) (f_equal (rename_term (fun i=>2+i)) OT) (under _ _ _ (under _ _ _ PI))
 (up 2 X) (under _ _ _ (under _ _ _ PM)) (Var 1) (Var 0));[apply under,here|apply here].
Defined.
Definition result O W S Q m q k C n D A F h I:=ArithmeticFusedClosureEnvironment.enveloped
 O S (reamount Q h I) (K W) m (Succ q) k C (Succ n) (ext D A) F.
Lemma result_ren O W S Q m q k C n D A F h I f:rename_formula f (result O W S Q m q k C n D A F h I)=result
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f F) (rename_term f h) (rename_term f I).
Proof. unfold result;rewrite ArithmeticFusedClosureEnvironment.enveloped_ren,ArithmeticTypingOffsetReamount.at_amount_rename,
 ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition with_model G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I))
 X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X)):
 derives G (result O W S Q m q k C n D A F h I).
Proof.
 pose proof (and_left _ _ _ IN) as CI.
 pose proof (ArithmeticFusedClosureClassifierShift.transport G O W L J S Q m q k C n D E F
 ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI) ltac:(field CI)) as BASE.
 apply and_intro;[apply and_intro;[eapply and_left;eapply and_right;exact BASE|apply and_intro]|eapply and_right;eapply and_right;exact BASE].
 - apply and_intro;[eapply and_left;eapply and_left;exact BASE|apply and_intro;
   [eapply and_left;eapply and_right;eapply and_left;exact BASE|]].
   exact (entries G O W L J S Q N m q k C n D A E F h c s I OB OT IN X MX).
 - eapply and_right;eapply and_right;eapply and_left;exact BASE.
Defined.
Definition transport G O W L J S Q N m q k C n D A E F h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (IN:derives G (inputs O W L J S Q N m q k C n D A E F h c s I)):
 derives G (result O W S Q m q k C n D A F h I).
Proof.
 assert (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field (and_left _ _ _ (and_left _ _ _ IN))).
 eapply (ArithmeticFusedClosureShiftModels.allocate G J (K W) m (result O W S Q m q k C n D A F h I) ROOM).
 intros H f mv X MX;rewrite result_ren.
 pose proof (mv _ IN) as PI;rewrite inputs_ren in PI.
 eapply (with_model _ (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_parameters f N) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f E) (rename_term f F) (rename_term f h) (rename_term f c) (rename_term f s) (rename_term f I)
 (f_equal (rename_term f) OB) (f_equal (rename_term f) OT) PI X MX).
Defined.
Lemma result_sub O W S Q m q k C n D A F h I f:subst_formula f (result O W S Q m q k C n D A F h I)=result
 (subst_parameters f O) (ArithmeticWorkerConstructionSetup.subst_parameters f W)
 (ArithmeticTypingOffsetParameters.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_term f m) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D)
 (subst_term f A) (subst_term f F) (subst_term f h) (subst_term f I).
Proof. unfold result;rewrite ArithmeticFusedClosureEnvironment.enveloped_sub,ArithmeticTypingOffsetReamount.at_amount_subst,
 ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition seed O W L J S Q N m q k C n D A E h c s I:=And (ArithmeticFusedFutureEnvironmentStep.fixed W L J m)
 (And (conditions O) (And (Le (syntax_bound O) m)
 (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (K W)))
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C])
 (And (Le (Succ n) m) (And (Le (Succ q) m)
 (And (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)
 (And (ArithmeticFusedClosurePrefixShift.frame Q N (budget m) n D A h c s I)
 (Le (syntax_bound (K W)) (raw (sub Q))))))))))).
Lemma seed_ren O W L J S Q N m q k C n D A E h c s I f:
 rename_formula f (seed O W L J S Q N m q k C n D A E h c s I)=seed
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_parameters f N) (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f E) (rename_term f h) (rename_term f c) (rename_term f s) (rename_term f I).
Proof. unfold seed;cbn [rename_formula];rewrite ArithmeticFusedFutureEnvironmentStep.fixed_ren,conditions_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticFusedClosureEnvironment.enveloped_ren,
 ArithmeticFusedClosurePrefixShift.frame_ren,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Definition completed G O W L J S Q N m q k C n D A E h c s I F
 (H:derives G (seed O W L J S Q N m q k C n D A E h c s I))
 (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table (K W)) (Succ (worker_bound (K W))) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped (K W) (Succ n) k F)):
 derives G (inputs O W L J S Q N m q k C n D A E F h c s I).
Proof. unfold inputs;apply and_intro;[unfold ArithmeticFusedClosureClassifierShift.inputs;do 8 (apply and_intro;[field H|]);apply and_intro;assumption|apply and_intro;field H]. Defined.
Definition chosen O W S Q m q k C n D A E h I:=BEx (budget m)
 (And (ArithmeticHereditaryFacts.fact (shift_term (worker_table (K W))) (Succ (shift_term (worker_bound (K W))))
 ArithmeticHereditaryProgram.EnvShift [shift_term E;Var 0])
 (result (rename_parameters Datatypes.S O) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term m) (shift_term q) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term A) (Var 0) (shift_term h) (shift_term I))).
Local Opaque ArithmeticFusedAtomicAppendBudget.budget result.
Lemma chosen_ren O W S Q m q k C n D A E h I f:rename_formula f (chosen O W S Q m q k C n D A E h I)=chosen
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f E) (rename_term f h) (rename_term f I).
Proof. unfold chosen,BEx;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,result_ren,
 parameters_shift,ArithmeticWorkerConstructionSetup.parameters_shift,
 !ArithmeticTypingOffsetParameters.parameters_shift;cbn [map rename_term lift_rename];rewrite !rename_shift,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Definition chosen_intro G O W S Q m q k C n D A E h I F
 (BF:derives G (Le F (budget m)))
 (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table (K W)) (Succ (worker_bound (K W))) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (R:derives G (result O W S Q m q k C n D A F h I)):
 derives G (chosen O W S Q m q k C n D A E h I).
Proof.
 unfold chosen;apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero];rewrite result_sub,
 ArithmeticWorkerConstructionSetup.parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,parameters_inst.
 cbn [subst_term replace_zero map];rewrite !instantiate_shift_term;apply and_intro;[exact BF|apply and_intro;[|exact R]].
 unfold ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;
 cbn [subst_term replace_zero map];rewrite !instantiate_shift_term;exact SH.
Defined.
Definition construct G O W L J S Q N m q k C n D A E h c s I
 (OB:normal_bound N=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OT:normal_table N=ArithmeticTypingOffsetParameters.out_aux Q)
 (H:derives G (seed O W L J S Q N m q k C n D A E h c s I)):
 derives G (chosen O W S Q m q k C n D A E h I).
Proof.
 assert (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field (and_left _ _ _ H)).
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field H).
 assert (BE:derives G (Le E (budget m))).
 { eapply (ArithmeticFusedClosureBudget.bound G m q E);[apply ArithmeticCallBounds.forget_successor;field H|eapply and_left;eapply and_left;exact HE]. }
 assert (BN:derives G (Le n (budget m))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;field H|apply ArithmeticFusedAtomicAppendBudget.original]. }
 assert (BK:derives G (Le k (budget m))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C] 0 ltac:(field H))|].
   eapply transitive;[field H|apply ArithmeticFusedAtomicAppendBudget.original]. }
 pose proof (ArithmeticFusedClosureShiftModels.construct_shift G J (K W) m n k E ROOM BN BK BE (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ HE))))) as EX.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite seed_ren in PH.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite chosen_ren.
 (* The selected witness is bounded again by its stored envelope below. *)
 match goal with |-derives ?GG _=>
 pose (O':=rename_parameters Datatypes.S O);
 pose (W':=ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W);
 pose (L':=ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L);
 pose (J':=rename_parameters Datatypes.S J);
 pose (S':=ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S);
 pose (Q':=ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q);
 pose (N':=rename_parameters Datatypes.S N);
 assert (CI:derives GG (inputs O' W' L' J' S' Q' N' (shift_term m) (shift_term q) (shift_term k) (shift_term C)
 (shift_term n) (shift_term D) (shift_term A) (shift_term E) (Var 0) (shift_term h) (shift_term c) (shift_term s) (shift_term I))) end.
 { eapply completed;[apply under;exact PH|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. }
 eapply (chosen_intro _ O' W' S' Q' (shift_term m) (shift_term q) (shift_term k) (shift_term C) (shift_term n) (shift_term D)
 (shift_term A) (shift_term E) (shift_term h) (shift_term I) (Var 0)).
 - exact (ArithmeticFusedClosureClassifierShift.environment_bound _ O' W' L' J' S' Q' (shift_term m) (shift_term q)
   (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (Var 0) (and_left _ _ _ CI)).
 - eapply and_left;eapply and_right;apply here.
 - eapply (transport _ O' W' L' J' S' Q' N' (shift_term m) (shift_term q) (shift_term k) (shift_term C)
   (shift_term n) (shift_term D) (shift_term A) (shift_term E) (Var 0) (shift_term h) (shift_term c) (shift_term s) (shift_term I));
   [exact (f_equal (rename_term Datatypes.S) OB)|exact (f_equal (rename_term Datatypes.S) OT)|exact CI].
Defined.
End ArithmeticFusedClosureShift.
Print Assumptions ArithmeticFusedClosureShift.point.
Print Assumptions ArithmeticFusedClosureShift.image.
Print Assumptions ArithmeticFusedClosureShift.entries.
Print Assumptions ArithmeticFusedClosureShift.transport.
Print Assumptions ArithmeticFusedClosureShift.construct.
