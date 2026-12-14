(** Interpret the selected tower digit as the actual bound on a generated
    worker environment. Every existing lookup, replacement and typing entry
    is retained in the very same tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticOrderDifference
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockEnlargement
  ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedSingleSetup
  ArithmeticFusedBetaReset ArithmeticFusedDataEnvironment ArithmeticIdentityReplaceSetup ArithmeticBinaryConstructors ArithmeticArgumentPruning
  ArithmeticContextInsertionSyntax ArithmeticCheckerProgram ArithmeticBoundedClauseSyntax ArithmeticCheckerFacts ArithmeticTowerSyntax ArithmeticTowerRowSyntax
  ArithmeticWorkerBodyRows ArithmeticWorkerBodyReserve ArithmeticTermTowerBounds.
Module ArithmeticWorkerBodyEnvironment.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax
  ArithmeticWorkerBodyReserve.ArithmeticWorkerBodyReserve.

Theorem digit_order G h M b T i j a v (HS:derives G (segment h M b T))
 (IJ:derives G (Le i j)) (J:derives G (Le j h)) (DA:derives G (digitF T b i a)) (DV:derives G (digitF T b j v)) :
 derives G (Le a v).
Proof.
 pose proof (renaming _ _ S HS) as P;rewrite segment_rename in P.
 pose proof (renaming _ _ S J) as K;cbn [rename_formula] in K.
 pose proof (renaming _ _ S DA) as PA;rewrite bounded_digit_rename in PA.
 pose proof (renaming _ _ S DV) as PV;rewrite bounded_digit_rename in PV.
 eapply ex_elim;[exact (ArithmeticOrderDifference.total G i j IJ)|].
 unfold shift_formula;cbn [rename_formula].
 eapply ArithmeticWorkerBodyRows.at_offset;[apply under;exact P|apply under;exact PA| |].
 - eapply left_equality;[eapply and_right;apply here|apply under;exact K].
 - eapply digit_index;[eapply and_right;apply here|apply under;exact PV]. Qed.

Definition widen G P N Q L B r k C n D E (HB:derives G (Le L B))
 (H:derives G (ArithmeticJointEnvironment.environment P N Q L r k C n D E)) :
 derives G (ArithmeticJointEnvironment.environment P N Q B r k C n D E).
Proof.
 apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|]].
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound P) G _ HB) as PH;unfold raise in PH;cbn [rename_formula] in PH.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound P) G _ H) as PE;unfold raise in PE;rewrite ArithmeticJointEnvironment.environment_rename in PE.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 apply (ArithmeticBoundedBlockEnlargement.widen 2 _ (up 2 L));[apply under,under;exact PH|].
 eapply ArithmeticJointEnvironment.use;[apply under,under;exact PE|apply under,here|apply here]. Defined.

Definition allocated H q n D A U v E:=And (ArithmeticFusedBetaReset.push H n U E)
 (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H) v q (Succ n)
    (binary GExtend D A) n D (binary GExtend E U)).
Definition environment H q n D A U v:=BEx (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))
 (allocated (rename_parameters S H) (shift_term q) (shift_term n) (shift_term D) (shift_term A) (shift_term U) (shift_term v) (Var 0)).
Lemma allocated_rename H q n D A U v E f : rename_formula f (allocated H q n D A U v E)=
 allocated (rename_parameters f H) (rename_term f q) (rename_term f n) (rename_term f D)
  (rename_term f A) (rename_term f U) (rename_term f v) (rename_term f E).
Proof. unfold allocated,ArithmeticFusedBetaReset.push;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,
 ArithmeticJointEnvironment.environment_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma allocated_subst H q n D A U v E f : subst_formula f (allocated H q n D A U v E)=
 allocated (subst_parameters f H) (subst_term f q) (subst_term f n) (subst_term f D)
  (subst_term f A) (subst_term f U) (subst_term f v) (subst_term f E).
Proof. unfold allocated,ArithmeticFusedBetaReset.push;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,
 ArithmeticJointEnvironment.environment_subst;cbn [map subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma env_rename H q n D A U v f : rename_formula f (environment H q n D A U v)=
 environment (rename_parameters f H) (rename_term f q) (rename_term f n) (rename_term f D)
  (rename_term f A) (rename_term f U) (rename_term f v).
Proof. unfold environment,BEx;cbn [rename_formula rename_term];rewrite allocated_rename,ArithmeticFusedBetaReset.setup_shift,!rename_shift;reflexivity. Qed.
Definition at_digit G H q n D A U v (B:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) v))
 (F:derives G (ArithmeticFusedBetaReset.result H q n D A U)) : derives G (environment H q n D A U v).
Proof.
 pose proof (renaming _ _ S B) as PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedDataEnvironment.limit_rename in PB.
 eapply ex_elim;[exact F|];unfold shift_formula;rewrite env_rename.
 apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula subst_term replace_zero];
 rewrite allocated_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[eapply and_left;apply here|];apply and_intro;[eapply and_left;do 2 eapply and_right;apply here|].
 apply widen with (L:=ArithmeticFusedDataEnvironment.limit (shift_term n) (shift_term D) (shift_term A) (shift_term U));
 [apply under;exact PB|do 3 eapply and_right;apply here]. Defined.

(** For a known digit of the reserved row the genuine lower environment can
    be reused with that digit, or with the terminal digit of the supplied prefix. *)
Definition lower G H q n D Ann body A C U av bv
 (L:derives G (ArithmeticFusedBetaReset.lower H q n D Ann body A C U av bv)) : derives G (ArithmeticFusedBetaReset.result H q n D A U).
Proof. do 5 eapply and_right;exact L. Defined.
Definition charged_environment G H h M b T R i w z q n D Ann body A C U av bv
 (HS:derives G (segment h M b T)) (J:derives G (Le (room R i (Succ q)) h))
 (DW:derives G (digitF T b i w)) (DZ:derives G (digitF T b h z))
 (BX:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) (ArithmeticTermTowerBounds.iterate 313 w)))
 (L:derives G (ArithmeticFusedBetaReset.lower H q n D Ann body A C U av bv)) :
 derives G (And (Le (ArithmeticFusedDataEnvironment.limit n D A U) z) (environment H q n D A U z)).
Proof.
 pose proof (renaming _ _ S HS) as PS;rewrite segment_rename in PS.
 pose proof (renaming _ _ S DZ) as PZ;rewrite bounded_digit_rename in PZ.
 pose proof (renaming _ _ S (lower _ _ _ _ _ _ _ _ _ _ _ _ L)) as PL;rewrite ArithmeticFusedBetaReset.result_rename in PL.
 eapply ex_elim;[exact (allocate G h M b T R i w q n D A U HS J DW BX)|].
 unfold shift_formula;cbn [rename_formula];rewrite ArithmeticFusedDataEnvironment.limit_rename,env_rename.
 match goal with |-derives (?F::?G0) _=>pose proof (and_right _ _ _ (here G0 F)) as Hsel end.
 pose proof (and_right _ _ _ (and_right _ _ _ Hsel)) as room_ok.
 match goal with |-derives ?Ctx _=>assert (BL:derives Ctx (Le (ArithmeticFusedDataEnvironment.limit (shift_term n) (shift_term D) (shift_term A) (shift_term U)) (shift_term z))) end.
 { eapply transitive;[eapply and_left;eapply and_right;exact Hsel|].
   eapply digit_order;[apply under;exact PS|eapply index_limit;exact room_ok|apply reflexive|eapply and_left;exact Hsel|apply under;exact PZ]. }
 apply and_intro;[exact BL|eapply at_digit;[exact BL|apply under;exact PL]]. Defined.
Definition selected_environment G H h M b T R i w z q n D Ann body A C U av bv
 (HS:derives G (segment h M b T)) (J:derives G (Le (room R i (Succ q)) h))
 (DW:derives G (digitF T b i w)) (DZ:derives G (digitF T b h z))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D U A))
 (B:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound (source H)) w))
 (L:derives G (ArithmeticFusedBetaReset.lower H q n D Ann body A C U av bv)) :
 derives G (And (Le (ArithmeticFusedDataEnvironment.limit n D A U) z) (environment H q n D A U z)).
Proof.
 eapply charged_environment;[exact HS|exact J|exact DW|exact DZ|exact (typed_data _ _ _ _ _ _ _ TU B)|exact L].
Defined.
End ArithmeticWorkerBodyEnvironment.
Print Assumptions ArithmeticWorkerBodyEnvironment.digit_order.
Print Assumptions ArithmeticWorkerBodyEnvironment.at_digit.
Print Assumptions ArithmeticWorkerBodyEnvironment.selected_environment.
