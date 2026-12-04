(** The actual generated lambda-body call has a typed input, a literal Push
    and a joint environment bounded from its data fields. All are constructed
    before the replacement of this body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations
 ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentCompletion
 ArithmeticTypedSingleSetup ArithmeticTypedSingleConstruction ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIdentityLimit ArithmeticFusedDataEnvironment ArithmeticJointEnvironment
 ArithmeticJointBetaInputs ArithmeticTypedSingleFrame ArithmeticTypedLiftSetup ArithmeticTypingShiftCarrier
 ArithmeticRelativeModelCarrier ArithmeticHereditaryProgram ArithmeticTypedLambdaBody ArithmeticTypedReplacementSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticFusedSingleFields ArithmeticNumericFiniteModel ArithmeticScopeCarrier ArithmeticPairDeductions ArithmeticCallBounds ArithmeticNormalizedProgram.
Module ArithmeticFusedBetaReset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Definition push H n u E:=fact (ArithmeticHereditaryNormalSetup.worker_table (target H))
 (Succ (ArithmeticHereditaryNormalSetup.worker_bound (target H))) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push)
 [Zero;n;u;binary GExtend E u].
Definition point H r n D A u E:=And (Le E (ArithmeticFusedIdentityLimit.bound n)) (And (push H n u E)
 (ArithmeticJointEnvironment.environment (new_source H) (target H) (target H)
  (ArithmeticFusedDataEnvironment.limit n D A u) r (Succ n) (binary GExtend D A) n D (binary GExtend E u))).
Definition result H r n D A u:=BEx (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))
 (point (rename_parameters Datatypes.S H) (shift_term r) (shift_term n) (shift_term D) (shift_term A) (shift_term u) (Var 0)).
Lemma point_bounded H r n D A u E : bounded (point H r n D A u E).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply ArithmeticJointEnvironment.environment_bounded]]. Qed.
Lemma result_bounded H r n D A u : bounded (result H r n D A u).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename H r n D A u E f : rename_formula f (point H r n D A u E)=
 point (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D)
 (rename_term f A) (rename_term f u) (rename_term f E).
Proof. unfold point,push;cbn [rename_formula ];rewrite ArithmeticFusedIdentityLimit.bound_rename,fact_rename,ArithmeticJointEnvironment.environment_rename,
 ArithmeticFusedDataEnvironment.limit_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_subst H r n D A u E f : subst_formula f (point H r n D A u E)=
 point (subst_parameters f H) (subst_term f r) (subst_term f n) (subst_term f D)
 (subst_term f A) (subst_term f u) (subst_term f E).
Proof. unfold point,push;cbn [subst_formula ];rewrite ArithmeticFusedIdentityLimit.bound_subst,fact_subst,ArithmeticJointEnvironment.environment_subst,
 ArithmeticFusedDataEnvironment.limit_subst;cbn [map subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma setup_shift H f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S H)=
 rename_parameters Datatypes.S (rename_parameters f H).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma result_rename H r n D A u f : rename_formula f (result H r n D A u)=
 result (rename_parameters f H) (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f A) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,setup_shift,!rename_shift;reflexivity. Qed.
Definition introduce_at G H d r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (ArithmeticFusedSingleFields.permits H d r n D A u a av E)) : derives G (result H r n D A u).
Proof.
 apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero].
 rewrite point_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact (ArithmeticIdentityReplaceOperations.identity_code G (identity H) n E
 (ArithmeticTypedSingleFrame.identity_value G H d n D A u a av E (and_left _ _ _ HF)))|apply and_intro].
 - eapply ArithmeticFusedIdentityLimit.identity_bound;
   [exact (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM))|
    exact (ArithmeticIdentityReplaceSetup.source_model G (identity H) (identity_model G H HM))| |
    exact (ArithmeticTypedSingleFrame.identity_value G H d n D A u a av E (and_left _ _ _ HF))].
   eapply transitive;[apply ArithmeticElementaryIdentityExport.limit_monotone;exact (ArithmeticTypedSingleFrame.normal_bound G H d n D A u a av E HM (and_left _ _ _ HF))|
    exact (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM))].
 - apply and_intro;[|exact (ArithmeticFusedDataEnvironment.environment_at G H d r n D A u a av E HM HF)].
   eapply ArithmeticTypedSingleConstruction.worker_export;[exact HM|].
   eapply and_left;exact (ArithmeticTypedSingleFrame.root_scope G H d n D A u a av E HM (and_left _ _ _ HF)).
Defined.
Definition introduce G H r n D A u a av E (HM:derives G (conditions H))
 (HF:derives G (ArithmeticTypedSingleFrame.frame H r n D A u a av E)) : derives G (result H r n D A u).
Proof. eapply introduce_at;[exact HM|exact (ArithmeticFusedSingleFields.same_rank _ _ _ _ _ _ _ _ _ _ HF)]. Defined.
Definition formation_bound G H n D A a av (HM:derives G (conditions H))
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)))
 (N:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av])):
 derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (models _ _ HM)) as md.
 eapply transitive;[exact (ArithmeticNumericFiniteModel.natural_value_bound G _ _ a av (ArithmeticHereditaryNormalSetup.original_model _ _ md) (and_left _ _ _ N) (and_right _ _ _ N))|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
 eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;A;unary TSort a] 3 T)|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply ArithmeticScopeCarrier.carrier_bound;exact (lookup_scope_cover _ _ HM)].
Defined.
Definition construct_guarded G H r n D A u a av
 (HM:derives G (conditions H))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u))
 (HA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H))
 (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]))
 (BR:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (Le av r))) (BW:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))) :
 derives G (result H r n D A u).
Proof.
 assert (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound (identity H)))).
 { eapply transitive;[apply reflects;exact (field_bound G _ _
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A] 0 NA)|exact (source_normal_cover G H HM)]. }
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S TA) as PTA;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in PTA.
 pose proof (renaming _ _ Datatypes.S NA) as PNA;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PNA.
 pose proof (renaming _ _ Datatypes.S TU) as PTU;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PTU.
 pose proof (renaming _ _ Datatypes.S NU) as PNU;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PNU.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in PBR.
 pose proof (renaming _ _ Datatypes.S (formation_bound _ _ _ _ _ _ _ HM TA HA)) as PA;cbn [rename_formula] in PA.
 pose proof (renaming _ _ Datatypes.S BW) as PBW;cbn [rename_formula] in PBW.
 eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G
  (ArithmeticIdentityReplaceSetup.normal_bound (identity H)) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))
  (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)) (ArithmeticIdentityReplaceSetup.syntax_table (identity H))
  (ArithmeticIdentityReplaceSetup.source_table (identity H))
  n (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.source_model G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM))
  (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM)) BN)|].
 unfold shift_formula;rewrite result_rename.
 eapply (introduce_at _ (rename_parameters Datatypes.S H) (shift_term av) (shift_term r) _ _ _ _ (shift_term a) (shift_term av) (Var 0));[apply under;exact PM|].
 unfold ArithmeticFusedSingleFields.permits;apply and_intro;[|apply and_intro;apply under;assumption].
 do 5 (apply and_intro;[apply under;assumption|]);apply and_intro;[apply reflexive|apply and_intro;[apply under;exact PA|]].
 apply and_intro;[eapply and_left;eapply and_right;apply here|apply eq_reflexivity].
Defined.
Definition construct G H r n D A u a av
 (HM:derives G (conditions H))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D u A))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n u))
 (HA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H))
 (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]))
 (BR:derives G (Le av r)) (BW:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))) :
 derives G (result H r n D A u).
Proof. eapply (construct_guarded G H r n D A u a av);try eassumption;apply imp_intro,under;exact BR. Defined.
Definition source_fact G H op xs (HM:derives G (conditions H))
 (HF:derives G (fact (ArithmeticHereditaryNormalSetup.normal_table (source H))
  (Succ (ArithmeticHereditaryNormalSetup.normal_bound (source H))) (ArithmeticNormalizedProgram.slot op) xs)) :
 derives G (fact (ArithmeticHereditaryNormalSetup.normal_table (new_source H))
  (Succ (ArithmeticHereditaryNormalSetup.normal_bound (new_source H))) (ArithmeticNormalizedProgram.slot op) xs).
Proof.
 pose proof (models G H HM) as M.
 pose proof (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M) as MP.
 pose proof (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M) as MS.
 pose proof (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M) as MT.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs);
 [| |exact (ArithmeticHereditaryNormalSetup.original_model G (source H) MS)|
 exact (ArithmeticHereditaryNormalSetup.original_model G (new_source H) MT)|
 exact (ArithmeticHereditaryNormalSetup.normal_model G (source H) MS)|
 exact (ArithmeticHereditaryNormalSetup.normal_model G (new_source H) MT)|exact HF].
 - eapply transitive;[exact (ArithmeticTypedLiftSetup.source_normal_cover G (lift_setup H) M)|].
   eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_auxiliary_bound G (source_transport H) MP)|
    exact (ArithmeticTypedLiftSetup.source_output_normal_cover G (lift_setup H) M)].
 - eapply transitive;[exact (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) M)|].
   eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_target_bound G (source_transport H) MP)|
    exact (ArithmeticTypedLiftSetup.source_output_cover G (lift_setup H) M)].
Defined.
Definition lower H q n D Ann body A B U av bv:=And (Le av q) (And (Le bv (Succ q))
 (And (Eq Ann A) (And (ArithmeticTypedEnvironmentSyntax.typing (new_source H) (Succ n) (binary GExtend D A) body B)
 (And (ArithmeticHereditaryNormalSyntax.normal (new_source H) (Succ n) body) (result H q n D A U))))).
Lemma lower_bounded H q n D Ann body A B U av bv : bounded (lower H q n D Ann body A B U av bv).
Proof. unfold lower;apply bounded_and;[constructor|apply bounded_and;[constructor|apply bounded_and;[constructor|]]].
 apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply result_bounded]]. Qed.
Definition beta G P H q k C f u U A B Ann body Anew Bnew n D a av b bv
 (MP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (HM:derives G (conditions H))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing P k C A (unary TSort a)))
 (TB:derives G (ArithmeticTypedEnvironmentSyntax.typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table P) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table P) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) Natural [b;bv]))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P (Succ q) k C f (binary TPi A B) (binary TLam Ann body)))
 (TF:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D (binary TLam Ann body) (binary TPi Anew Bnew)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n (binary TLam Ann body)))
 (TD:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D Anew (unary TSort a)))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D U Anew))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n U))
 (ND:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source H))) Natural [a;av]))
 (BW:derives G (Le q (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))) :
 derives G (lower H q n D Ann body Anew Bnew U av bv).
Proof.
 pose proof (ArithmeticJointBetaInputs.beta G P (source H) q k C f u A B Ann body Anew Bnew n D a av b bv MP
  (ArithmeticTypedLiftSetup.source_model G (lift_setup H) (models G H HM)) HN HA TA TB NA NB HH TF NF) as K.
 pose proof (and_left _ _ _ K) as BA.
 pose proof (and_left _ _ _ (and_right _ _ _ K)) as BB.
 pose proof (and_right _ _ _ (and_right _ _ _ K)) as KT.
 pose proof (and_left _ _ _ KT) as BT.
 pose proof (and_right _ _ _ KT) as BN.
 pose proof (and_left _ _ _ BT) as EQ.
 apply and_intro;[exact BA|apply and_intro;[exact BB|apply and_intro;[exact EQ|apply and_intro]]].
 - exact (source_fact G H ArithmeticNormalizedProgram.Typing [Succ n;binary GExtend D Anew;body;Bnew] HM (and_right _ _ _ BT)).
 - apply and_intro;[exact (source_fact G H ArithmeticNormalizedProgram.Normal [Succ n;body] HM (and_right _ _ _ BN))|].
   eapply construct;[exact HM|exact TD| |exact TU|exact NU|exact ND|exact BA|exact BW].
   eapply two_equal;[apply eq_reflexivity|exact EQ|eapply and_left;exact BN].
Defined.
End ArithmeticFusedBetaReset.
Print Assumptions ArithmeticFusedBetaReset.construct_guarded.
Print Assumptions ArithmeticFusedBetaReset.lower_bounded.
Print Assumptions ArithmeticFusedBetaReset.beta.
