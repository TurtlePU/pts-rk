(** Select the singleton worker rows for a source application at the
    actual level of its normalized domain. Build the singleton from the
    two source-child images and recover the body typing by inversion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceImages
 ArithmeticTypedSourceImageApplication ArithmeticNormalViews ArithmeticTypedLambdaBody
 ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleOperations
 ArithmeticIdentityReplaceSetup ArithmeticFusedBetaReset ArithmeticFusedDataEnvironment
 ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticTypingContext
 ArithmeticTypedSourcePairedWorker ArithmeticTypedSourceNeutralWorker.
Module ArithmeticTypedSourceWorkerSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Module S:=ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Module L:=ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module F:=ArithmeticFusedWorkerStep.ArithmeticFusedWorkerStep.
Module T:=ArithmeticFusedWorkerRow.ArithmeticFusedWorkerRow.
Module B:=ArithmeticFusedBetaReset.ArithmeticFusedBetaReset.
Module P0:=ArithmeticTypedSourcePairedWorker.ArithmeticTypedSourcePairedWorker.
Module N0:=ArithmeticTypedSourceNeutralWorker.ArithmeticTypedSourceNeutralWorker.
Module J:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module K:=ArithmeticFusedDataEnvironment.ArithmeticFusedDataEnvironment.

Definition seed H r n D U V x b:=And (T.wf (S.target H) n D)
 (And (typing (S.new_source H) (Succ n) (ext D U) V (sort b))
 (And (normal (S.new_source H) (Succ n) V) (B.result H r n D U x))).
Definition prepare G H n D f u A C F0 x df fi du ui z U V m w a av b bv
 (HM:derives G (S.conditions H))
 (CH:derives G (X.values (S.source H) n D f u A C F0 x df fi du ui z U V m w a av b bv))
 (BW:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (S.identity H)))):
 derives G (seed H av n D U V x b).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as UX.
 pose proof (and_left _ _ _ UX) as IX;pose proof (and_right _ _ _ UX) as GR.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ GR))) as K0.
 pose proof (and_left _ _ _ K0) as NU;pose proof (and_right _ _ _ K0) as K1.
 pose proof (and_left _ _ _ K1) as NV;pose proof (and_right _ _ _ K1) as TYPES.
 pose proof (I.typed _ _ _ _ _ _ _ _ _ IX) as TX.
 apply and_intro.
 - eapply ArithmeticTypingContext.typing_context;[exact (normal_model G (S.target H) (L.new_target_model G (S.lift_setup H) (S.models G H HM)))|].
   exact (ArithmeticTypedSingleOperations.target_typing G H n D x U HM TX).
 - apply and_intro;[exact (B.source_fact G H J.Typing [Succ n;ext D U;V;sort b] HM (and_right _ _ _ TYPES))|].
   apply and_intro;[exact (B.source_fact G H J.Normal [Succ n;V] HM NV)|].
   eapply B.construct;[exact HM|eapply and_left;exact TYPES|exact NU|exact TX|exact (I.normal_value _ _ _ _ _ _ _ _ _ IX)|
   eapply and_left;exact GR|apply reflexive|exact BW].
Defined.

Definition lambda_parts G H n D f u A C Ann body x df fi du ui z U V m w a av b bv
 (HM:derives G (S.conditions H))
 (CH:derives G (X.values (S.source H) n D f u A C (lam Ann body) x df fi du ui z U V m w a av b bv)):
 derives G (And (Eq Ann U) (And (typing (S.new_source H) (Succ n) (ext D U) body V)
 (normal (S.new_source H) (Succ n) body))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as IF.
 pose proof (normal_model G (S.source H) (L.source_model G (S.lift_setup H) (S.models G H HM))) as MO.
 pose proof (ArithmeticNormalViews.node_children G LamNode _ _ _ _ _ n Ann body MO (I.normal_value _ _ _ _ _ _ _ _ _ IF)) as CHILD.
 pose proof (ArithmeticTypedLambdaBody.body G _ _ _ _ n D Ann body U V MO (and_left _ _ _ CHILD) (I.typed _ _ _ _ _ _ _ _ _ IF)) as TY.
 apply and_intro;[eapply and_left;exact TY|apply and_intro].
 - exact (B.source_fact G H J.Typing [Succ n;ext D U;body;V] HM (and_right _ _ _ TY)).
 - exact (B.source_fact G H J.Normal [Succ n;body] HM (and_right _ _ _ CHILD)).
Defined.

Definition neutral G H J0 M n D f u A C F0 x df fi du ui z U V m w a av b bv
 (HM:derives G (S.conditions H))
 (CH:derives G (X.values (S.source H) n D f u A C F0 x df fi du ui z U V m w a av b bv))
 (BW:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (S.identity H))))
 (ROW:derives G (T.row (S.new_source H) (S.target H) J0 M av))
 (DATA:derives G (T.data J0 V (sort b) (K.limit n D U x)))
 (ROOM:derives G (F.reset_room (S.target H) M av n D V (sort b) x))
 (QH:derives G (Le (F.sub av n V x M) (worker_bound (S.target H)))):
 derives G (N0.result (S.target H) M av n D V x b).
Proof.
 pose proof (prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HM CH BW) as S0.
 pose proof (and_left _ _ _ S0) as WF;pose proof (and_right _ _ _ S0) as S1.
 pose proof (and_left _ _ _ S1) as TC;pose proof (and_right _ _ _ S1) as S2.
 pose proof (and_left _ _ _ S2) as NC;pose proof (and_right _ _ _ S2) as RESET.
 pose proof (L.new_target_model G (S.lift_setup H) (S.models G H HM)) as MN.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S ROW) as PR;rewrite T.row_rename in PR.
 pose proof (renaming _ _ Datatypes.S DATA) as PD;unfold T.data,sort in PD;cbn [rename_formula] in PD;rewrite K.limit_rename,unary_rename in PD.
 pose proof (renaming _ _ Datatypes.S ROOM) as PO;rewrite F.reset_room_rename in PO;unfold sort in PO;rewrite unary_rename in PO.
 pose proof (renaming _ _ Datatypes.S QH) as PQ;unfold F.sub,ArithmeticHereditaryProgram.query in PQ;cbn [rename_formula] in PQ;rewrite ArithmeticCallSyntax.invoke_rename in PQ.
 pose proof (renaming _ _ Datatypes.S TC) as PT;rewrite typing_rename in PT;unfold ext,sort in PT;rewrite binary_rename,unary_rename in PT.
 pose proof (renaming _ _ Datatypes.S NC) as PN;rewrite normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S WF) as PW;unfold T.wf in PW;rewrite fact_rename in PW.
 eapply ex_elim;[exact RESET|];unfold shift_formula;rewrite N0.result_rename.
 eapply (N0.row _ (rename_parameters Datatypes.S (S.new_source H)) _ (shift_term J0) _ _ (Succ (shift_term n))
   (ext (shift_term D) (shift_term U)) _ _ (ext (Var 0) (shift_term x)) _ _ _ (K.limit (shift_term n) (shift_term D) (shift_term U) (shift_term x))).
 - apply under;exact PM.
 - apply under;exact PR.
 - eapply and_left;do 2 eapply and_right;apply here.
 - apply under;exact PQ.
 - apply under;exact PD.
 - eapply F.concrete_room;[apply under;exact PO|eapply and_left;eapply and_right;apply here].
 - apply under;exact PT.
 - apply under;exact PN.
 - apply under;exact PW.
 - do 3 eapply and_right;apply here.
Defined.

Definition paired_from_seed G H J0 M n D Ann body x U V av b (HM:derives G (S.conditions H))
 (S0:derives G (seed H av n D U V x b))
 (TB:derives G (typing (S.new_source H) (Succ n) (ext D U) body V))
 (NB:derives G (normal (S.new_source H) (Succ n) body))
 (ROW:derives G (T.row (S.new_source H) (S.target H) J0 M av))
 (DATA1:derives G (T.data J0 body V (K.limit n D U x)))
 (DATA:derives G (T.data J0 V (sort b) (K.limit n D U x)))
 (ROOM1:derives G (F.reset_room (S.target H) M av n D body V x))
 (ROOM:derives G (F.reset_room (S.target H) M av n D V (sort b) x))
 (QH:derives G (F.guards (S.target H) M av n Ann body V x)):
 derives G (P0.result (S.target H) M av n D Ann body V x b).
Proof.
 pose proof (and_left _ _ _ S0) as WF;pose proof (and_right _ _ _ S0) as S1.
 pose proof (and_left _ _ _ S1) as TC;pose proof (and_right _ _ _ S1) as S2.
 pose proof (and_left _ _ _ S2) as NC;pose proof (and_right _ _ _ S2) as RESET.
 pose proof (L.new_target_model G (S.lift_setup H) (S.models G H HM)) as MN.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S ROW) as PR;rewrite T.row_rename in PR.
 pose proof (renaming _ _ Datatypes.S DATA1) as PD1;unfold T.data in PD1;cbn [rename_formula] in PD1;rewrite K.limit_rename in PD1.
 pose proof (renaming _ _ Datatypes.S ROOM1) as PO1;rewrite F.reset_room_rename in PO1.
 pose proof (renaming _ _ Datatypes.S TB) as PT1;rewrite typing_rename in PT1;unfold ext in PT1;rewrite binary_rename in PT1.
 pose proof (renaming _ _ Datatypes.S NB) as PN1;rewrite normal_rename in PN1.
 pose proof (renaming _ _ Datatypes.S DATA) as PD;unfold T.data,sort in PD;cbn [rename_formula] in PD;rewrite K.limit_rename,unary_rename in PD.
 pose proof (renaming _ _ Datatypes.S ROOM) as PO;rewrite F.reset_room_rename in PO;unfold sort in PO;rewrite unary_rename in PO.
 pose proof (renaming _ _ Datatypes.S QH) as PQ;rewrite F.guards_rename in PQ.
 pose proof (renaming _ _ Datatypes.S TC) as PT;rewrite typing_rename in PT;unfold ext,sort in PT;rewrite binary_rename,unary_rename in PT.
 pose proof (renaming _ _ Datatypes.S NC) as PN;rewrite normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S WF) as PW;unfold T.wf in PW;rewrite fact_rename in PW.
 eapply ex_elim;[exact RESET|];unfold shift_formula;rewrite P0.result_rename.
 eapply (P0.row _ (rename_parameters Datatypes.S (S.new_source H)) _ (shift_term J0) _ _ _ _
   _ _ _ _ (shift_term U) (ext (Var 0) (shift_term x)) _ (K.limit (shift_term n) (shift_term D) (shift_term U) (shift_term x))).
 - apply under;exact PM.
 - apply under;exact PR.
 - apply under;exact PQ.
 - eapply and_left;do 2 eapply and_right;apply here.
 - apply under;exact PD1.
 - apply under;exact PD.
 - eapply F.concrete_room;[apply under;exact PO1|eapply and_left;eapply and_right;apply here].
 - eapply F.concrete_room;[apply under;exact PO|eapply and_left;eapply and_right;apply here].
 - apply under;exact PT1.
 - apply under;exact PN1.
 - apply under;exact PT.
 - apply under;exact PN.
 - apply under;exact PW.
 - do 3 eapply and_right;apply here.
Defined.

Definition lambda G H J0 M n D f u A C Ann body x df fi du ui z U V m w a av b bv
 (HM:derives G (S.conditions H))
 (CH:derives G (X.values (S.source H) n D f u A C (lam Ann body) x df fi du ui z U V m w a av b bv))
 (BW:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (S.identity H))))
 (ROW:derives G (T.row (S.new_source H) (S.target H) J0 M av))
 (DATA1:derives G (T.data J0 body V (K.limit n D U x)))
 (DATA:derives G (T.data J0 V (sort b) (K.limit n D U x)))
 (ROOM1:derives G (F.reset_room (S.target H) M av n D body V x))
 (ROOM:derives G (F.reset_room (S.target H) M av n D V (sort b) x))
 (QH:derives G (F.guards (S.target H) M av n Ann body V x)):
 derives G (P0.result (S.target H) M av n D Ann body V x b).
Proof.
 pose proof (prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HM CH BW) as S0.
 pose proof (lambda_parts G H n D f u A C Ann body x df fi du ui z U V m w a av b bv HM CH) as LP.
 pose proof (and_right _ _ _ LP) as LT;pose proof (and_left _ _ _ LT) as TB;pose proof (and_right _ _ _ LT) as NB.
 eapply paired_from_seed;[exact HM|exact S0|exact TB|exact NB|exact ROW|exact DATA1|exact DATA|exact ROOM1|exact ROOM|exact QH].
Defined.
End ArithmeticTypedSourceWorkerSelection.
Print Assumptions ArithmeticTypedSourceWorkerSelection.neutral.
Print Assumptions ArithmeticTypedSourceWorkerSelection.lambda.
