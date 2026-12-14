(** Exhaustive original context lookup yields every typed single-substitution entry. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticDomainDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame
 ArithmeticTypedSingleFresh ArithmeticTypedSingleSuccessor ArithmeticLookupViews ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointEnvironment ArithmeticTypedSingleOperations
 ArithmeticTypedSingleInput ArithmeticTypedSingleLookups ArithmeticTypedSingleReplacement ArithmeticTypedClassRecovery
 ArithmeticTypedLiftOperations ArithmeticTypedLiftFresh ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionSetup ArithmeticInputReplacementCancellation ArithmeticHereditaryProgram
 ArithmeticStructuralCallBounds ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticVariableListBounds ArithmeticExponentLaws
 ArithmeticTypedSingleConstruction ArithmeticArgumentPruning ArithmeticFusedLookupBound ArithmeticContextLookupModelSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax.
Module ArithmeticFusedSingleFields.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition origin C R n D:=And (model C R (Succ C)) (fact R (Succ C) Context [n;D]).
Lemma origin_rename C R n D f : rename_formula f (origin C R n D)=
 origin (rename_term f C) (rename_term f R) (rename_term f n) (rename_term f D).
Proof. unfold origin;cbn [rename_formula];rewrite model_rename,fact_rename;reflexivity. Qed.

Definition variable_limit n:=unary TVar (Exp (ArithmeticNumericEnvelopes.ambient n)).
Definition limit C n A u:=Add (Add A u)
 (Add (ArithmeticContextLookupModelSyntax.completion_limit C) (variable_limit n)).
Lemma limit_rename C n A u f : rename_term f (limit C n A u)=
 limit (rename_term f C) (rename_term f n) (rename_term f A) (rename_term f u).
Proof. unfold limit,variable_limit;cbn [rename_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,
 ArithmeticArgumentPruning.unary_rename;cbn [rename_term];rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Local Lemma subst_unary tag x f : subst_term f (unary tag x)=unary tag (subst_term f x).
Proof. unfold unary,atom;rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma limit_subst C n A u f : subst_term f (limit C n A u)=
 limit (subst_term f C) (subst_term f n) (subst_term f A) (subst_term f u).
Proof. unfold limit,variable_limit;cbn [subst_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst,
 subst_unary;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.

(** The source formation may be at an arbitrary grade. Only a lambda
    image constrains the rank of the replacement worker. *)
Definition permits H d r n D A u a av E:=And (frame H d n D A u a av E)
 (And (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))
      (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (Le av r))).
Lemma permits_ren H d r n D A u a av E f:rename_formula f (permits H d r n D A u a av E)=
 permits (rename_parameters f H) (rename_term f d) (rename_term f r) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f u) (rename_term f a) (rename_term f av) (rename_term f E).
Proof. unfold permits;cbn [rename_formula];rewrite frame_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Definition same_rank G H r n D A u a av E (F:derives G (frame H r n D A u a av E)):derives G (permits H r r n D A u a av E).
Proof. apply and_intro;[exact F|apply and_intro;[exact (worker_rank_bound _ _ _ _ _ _ _ _ _ _ F)|apply imp_intro,under;exact (rank_bound _ _ _ _ _ _ _ _ _ _ F)]]. Defined.
Definition cancel_at G H d r n D A u a av E V B
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E))
 (NV:derives G (ArithmeticIdentityReplaceSyntax.normal true (identity H) n V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H))
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B])) :
 derives G (ArithmeticTypedEnvironmentSyntax.replaced (target H) r n (binary GExtend E u) B V).
Proof.
 pose proof (models G H HM) as M.
 pose proof (ArithmeticTypedSingleInput.construct G (worker H) (identity H) (new_source H) n V B
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M)
  (identity_syntax_cover G H HM) (identity_normal_cover G H HM) (ArithmeticTypedLiftSetup.source_completion_cover G (lift_setup H) M) NV HS) as HB.
 apply (ArithmeticTypedSingleReplacement.export G (worker H) (target H) ArithmeticHereditaryProgram.Replace
  [r;n;binary GExtend E u;B;V] (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M)
  (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M) (ArithmeticTypedLiftOperations.target_completion_cover G (lift_setup H) M)
  (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M)).
 exact (ArithmeticInputReplacementCancellation.with_identity G (worker H) (identity H) r n E V u B
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM)
  (identity_syntax_cover G H HM) (identity_worker_cover G H HM) (and_left _ _ _ (and_right _ _ _ HF))
  NV (identity_value G H d n D A u a av E (and_left _ _ _ HF)) (root G H d n D A u a av E HM (and_left _ _ _ HF))
  (and_right _ _ _ HB) (and_left _ _ _ HB)).
Defined.
Definition output H C r n D A u E i B:=ArithmeticJointEnvironment.witness (new_source H) (target H) (target H) (limit C n A u) r (Succ n)
 (binary GExtend D A) n D (binary GExtend E u) i B.
Lemma output_rename H C r n D A u E i B f : rename_formula f (output H C r n D A u E i B)=
 output (rename_parameters f H) (rename_term f C) (rename_term f r) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f u) (rename_term f E) (rename_term f i) (rename_term f B).
Proof. unfold output;rewrite ArithmeticJointEnvironment.witness_rename,limit_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma output_subst H C r n D A u E i B f : subst_formula f (output H C r n D A u E i B)=
 output (subst_parameters f H) (subst_term f C) (subst_term f r) (subst_term f n) (subst_term f D)
 (subst_term f A) (subst_term f u) (subst_term f E) (subst_term f i) (subst_term f B).
Proof. unfold output;rewrite ArithmeticJointEnvironment.witness_subst,limit_subst;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition index_equal G H C r n D A u E i B j (HI:derives G (Eq i j))
 (HW:derives G (output H C r n D A u E i B)) : derives G (output H C r n D A u E j B).
Proof.
 pose proof (eq_subst G i j (output (rename_parameters Datatypes.S H) (shift_term C) (shift_term r) (shift_term n)
  (shift_term D) (shift_term A) (shift_term u) (shift_term E) (Var 0) (shift_term B))) as HE.
 unfold inst in HE;rewrite !output_subst,!parameters_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE HI HW).
Defined.
Definition fresh_at G H d C r n D A u a av E B
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;A;B])) :
 derives G (output H C r n D A u E Zero B).
Proof.
 pose proof (models G H HM) as M.
 pose proof (root G H d n D A u a av E HM (and_left _ _ _ HF)) as HR.
 pose proof (ArithmeticTypedSingleOperations.normal_identity G H n A HM
  (type_normal G H d n D A u a av E (and_left _ _ _ HF))) as NA.
 unfold output;eapply (ArithmeticJointEnvironment.witness_intro _ _ _ _ _ _ _ _ _ _ _ _ _ u A).
 - unfold limit;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
 - unfold limit;eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
 - exact (ArithmeticTypedSingleLookups.fresh G (worker H) (target H) n E u
   (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
   (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M) HR).
 - exact (cancel_at G H d r n D A u a av E A B HM HF NA HS).
 - exact (ArithmeticTypedSingleOperations.target_typing G H n D u A HM (value_typing G H d n D A u a av E (and_left _ _ _ HF))).
 - apply imp_intro.
   pose proof (and_right _ _ _ (and_right _ _ _ HF)) as guard.
   assert (lim:derives _ (Le av r)) by (eapply imp_elim;[apply under;exact guard|apply here]).
     eapply ArithmeticTypedClassRecovery.value;
     [try apply under;exact (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M)|try apply under;exact (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M)|
      apply under;exact (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) M)|try apply under;exact (ArithmeticTypedLiftSetup.source_normal_cover G (lift_setup H) M)|
      apply under;exact (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M)|try apply under;exact (ArithmeticTypedLiftSetup.source_output_cover G (lift_setup H) M)|
      apply under;exact (ArithmeticTypedLiftSetup.source_output_normal_cover G (lift_setup H) M)|
      apply under;eapply and_left;exact (insertion G H d n D A u a av E HM (and_left _ _ _ HF))|apply under;exact HS|
      apply under;exact (rank_numeral G H d n D A u a av E (and_left _ _ _ HF))|exact lim|
      apply under;exact (type_typing G H d n D A u a av E (and_left _ _ _ HF))].
Defined.
Definition at_numeral_at G H d C R r n D A u a av E i V B b
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E))
 (HO:derives G (origin C R n D)) (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B]))
 (HN:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table (identity H)) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) Natural [b;i]))
 (CB:derives G (Le b (Exp (ArithmeticNumericEnvelopes.ambient i)))) :
 derives G (output H C r n D A u E (Succ i) B).
Proof.
 pose proof (models G H HM) as M.
 pose proof (type_typing G H d n D A u a av E (and_left _ _ _ HF)) as HT.
 pose proof (ArithmeticTypedSingleOperations.recover G H n D A (unary TSort a) i V HM HT HI HL) as HV.
 pose proof (ArithmeticTypedSingleOperations.lookup_normal G H n D A (unary TSort a) i V HM HT HV) as NV.
 pose proof (root G H d n D A u a av E HM (and_left _ _ _ HF)) as HR.
 pose proof (ArithmeticTypedSingleLookups.source_identity G (worker H) (identity H) n E i b
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (identity_syntax_cover G H HM) (identity_worker_cover G H HM)
  (normal_bound G H d n D A u a av E HM (and_left _ _ _ HF)) (identity_value G H d n D A u a av E (and_left _ _ _ HF)) HN HI) as HG.
 unfold output;eapply (ArithmeticJointEnvironment.witness_intro _ _ _ _ _ _ _ _ _ _ _ _ _ (unary TVar b) V).
 - eapply transitive;[|unfold limit;eapply transitive;apply ArithmeticDigitBounds.extend_left].
   unfold variable_limit,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   eapply transitive;[exact CB|apply ArithmeticExponentLaws.monotone,ArithmeticNumericEnvelopes.scale_monotone,
     ArithmeticSuccessorDeductions.successor_monotone,ArithmeticCallBounds.forget_successor;exact HI].
 - eapply transitive;[|unfold limit;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
   exact (ArithmeticFusedLookupBound.field G C R _ _ n D i V (and_left _ _ _ HO)
    (ArithmeticHereditaryNormalSetup.original_model G (new_source H) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M))
    (and_right _ _ _ HO) HI HL).
 - exact (ArithmeticTypedSingleLookups.successor G (worker H) (target H) n E u i (unary TVar b)
    (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
    (ArithmeticTypedLiftOperations.target_completion_cover G (lift_setup H) M) (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M) HR HG).
 - exact (cancel_at G H d r n D A u a av E V B HM HF NV HS).
 - exact (ArithmeticTypedSingleSuccessor.variable_typing G H n D A (unary TSort a) E i b V HM HT HV HN HI HG).
 - apply imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedLiftFresh.variable_not_lambda|apply here].
Defined.
Definition successor_at G H d C R r n D A u a av E i V B
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E))
 (HO:derives G (origin C R n D)) (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B])) :
 derives G (output H C r n D A u E (Succ i) B).
Proof.
 assert (HC:derives G (Le (ArithmeticNumericEnvelopes.head_limit i) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))).
 { eapply transitive;[apply ArithmeticVariableListBounds.numeric_capacity;
   eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact HI|exact (normal_bound G H d n D A u a av E HM (and_left _ _ _ HF))]|
   exact (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM))]. }
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite permits_ren in PF.
 pose proof (renaming _ _ Datatypes.S HO) as PO;rewrite origin_rename in PO.
 pose proof (renaming _ _ Datatypes.S HI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G _ _ i
  (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM)) HC)|].
 unfold shift_formula;rewrite output_rename;cbn [rename_term].
 eapply (at_numeral_at _ (rename_parameters Datatypes.S H) (shift_term d));
 [apply under;exact PM|apply under;exact PF|apply under;exact PO|apply under;exact PI|
  apply under;exact PL|apply under;exact PS|eapply and_right;eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition from_lookup_at G H d C R r n D A u a av E i B
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E)) (HO:derives G (origin C R n D))
 (HI:derives G (Le (Succ i) (Succ n)))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) (binary GExtend D A) i B)) :
 derives G (output H C r n D A u E i B).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HO) as PO;unfold raise in PO;rewrite origin_rename in PO.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HF) as PF;unfold raise in PF;rewrite permits_ren in PF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G _ _ D A i B
  (ArithmeticHereditaryNormalSetup.original_model G (new_source H) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) (models G H HM))) HL)| |].
 - eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply fresh_at;
   [apply under;exact HM|apply under;exact HF|eapply and_right;apply here].
 - eapply eliminate;[|apply here].
   unfold raise;rewrite output_rename.
   eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply (successor_at _ (up_parameters 2 H) (up 2 d));
   [apply under;refine (weaken _ _ _ _ PM);apply context_inclusion;intros Z HZ;right;exact HZ|
    apply under;refine (weaken _ _ _ _ PF);apply context_inclusion;intros Z HZ;right;exact HZ|
    apply under;refine (weaken _ _ _ _ PO);apply context_inclusion;intros Z HZ;right;exact HZ|
    |eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
   apply reflects;eapply left_equality;
   [apply ArithmeticEquality.successor;eapply and_left;apply here|
    apply under;refine (weaken _ _ _ _ PI);apply context_inclusion;intros Z HZ;right;exact HZ].
Defined.
Definition entries_at G H d C R r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (permits H d r n D A u a av E)) (HO:derives G (origin C R n D)) : derives G
 (ArithmeticJointEnvironment.entries (new_source H) (target H) (target H) (limit C n A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HO) as PO;unfold raise in PO;rewrite origin_rename in PO.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H)) G _ HF) as PF;unfold raise in PF;rewrite permits_ren in PF.
 unfold ArithmeticJointEnvironment.entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup_at _ (up_parameters 2 H) (up 2 d));[relax PM|relax PF|relax PO|apply under,here|apply here].
Defined.
Definition environment_at G H d C R r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (permits H d r n D A u a av E)) (HO:derives G (origin C R n D)) :
 derives G (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H)
 (limit C n A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof.
 pose proof (ArithmeticTypedSingleConstruction.environment G H d n D A u a av E HM (and_left _ _ _ HF)) as HE.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|]].
 exact (entries_at G H d C R r n D A u a av E HM HF HO).
Defined.
Definition cancel G H r n D A u a av E V B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (NV:derives G (ArithmeticIdentityReplaceSyntax.normal true (identity H) n V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H))
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B])) :
 derives G (ArithmeticTypedEnvironmentSyntax.replaced (target H) r n (binary GExtend E u) B V).
Proof. eapply (cancel_at G H r r n D A u a av E V B);try eassumption;apply same_rank;exact HF. Defined.

Definition fresh G H C r n D A u a av E B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;A;B])) :
 derives G (output H C r n D A u E Zero B).
Proof. eapply (fresh_at G H r C r n D A u a av E B);try eassumption;apply same_rank;exact HF. Defined.

Definition at_numeral G H C R r n D A u a av E i V B b
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HO:derives G (origin C R n D)) (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B]))
 (HN:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table (identity H)) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) Natural [b;i]))
 (CB:derives G (Le b (Exp (ArithmeticNumericEnvelopes.ambient i)))) :
 derives G (output H C r n D A u E (Succ i) B).
Proof. eapply (at_numeral_at G H r C R r n D A u a av E i V B b);try eassumption;apply same_rank;exact HF. Defined.

Definition successor G H C R r n D A u a av E i V B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HO:derives G (origin C R n D)) (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B])) :
 derives G (output H C r n D A u E (Succ i) B).
Proof. eapply (successor_at G H r C R r n D A u a av E i V B);try eassumption;apply same_rank;exact HF. Defined.

Definition from_lookup G H C R r n D A u a av E i B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) (HO:derives G (origin C R n D))
 (HI:derives G (Le (Succ i) (Succ n)))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) (binary GExtend D A) i B)) :
 derives G (output H C r n D A u E i B).
Proof. eapply (from_lookup_at G H r C R r n D A u a av E i B);try eassumption;apply same_rank;exact HF. Defined.

Definition entries G H C R r n D A u a av E
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E)) (HO:derives G (origin C R n D)) : derives G
 (ArithmeticJointEnvironment.entries (new_source H) (target H) (target H) (limit C n A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof. eapply (entries_at G H r C R r n D A u a av E);try eassumption;apply same_rank;exact HF. Defined.

Definition environment G H C R r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (frame H r n D A u a av E)) (HO:derives G (origin C R n D)) :
 derives G (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H)
 (limit C n A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u)).
Proof. eapply (environment_at G H r C R r n D A u a av E);try eassumption;apply same_rank;exact HF. Defined.
End ArithmeticFusedSingleFields.
Print Assumptions ArithmeticFusedSingleFields.environment.
