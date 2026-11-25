(** Every original captured row retains its classifier envelope after an
    actual target shift. The small shift model is constructed and eliminated;
    direct zero replay and functionality identify every accepted new value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticScopeCarrier ArithmeticLookupScope ArithmeticModelCarrier
 ArithmeticJointApplicationBounds ArithmeticWorkerBodyRankOneOrigin ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly
 ArithmeticSupportedEnvironmentSyntax ArithmeticFusedClosureEnvironment ArithmeticFusedClosureBudget ArithmeticFusedClosureClassifiers
 ArithmeticFusedClosureShiftModels ArithmeticFusedClosureShiftEnvironment ArithmeticFusedAtomicAppendBudget ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedFutureEnvironmentStep ArithmeticFusedZeroFrameWitnesses ArithmeticPolynomialShiftSyntax.
Module ArithmeticFusedClosureClassifierShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Definition inputs O W L J S Q m q k C n D E F:=And (ArithmeticFusedFutureEnvironmentStep.fixed W L J m)
 (And (conditions O) (And (Le (syntax_bound O) m)
 (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (K W)))
 (And (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C])
 (And (Le (Succ n) m) (And (Le (Succ q) m)
 (And (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)
 (And (ArithmeticTypedEnvironmentSyntax.scoped (K W) (Succ n) k F)
 (ArithmeticHereditaryFacts.fact (worker_table (K W)) (Succ (worker_bound (K W))) ArithmeticHereditaryProgram.EnvShift [E;F]))))))))).
Lemma inputs_ren O W L J S Q m q k C n D E F f:rename_formula f (inputs O W L J S Q m q k C n D E F)=inputs
 (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f F).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedFutureEnvironmentStep.fixed_ren,conditions_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticFusedClosureEnvironment.enveloped_ren,
 ArithmeticTypedEnvironmentSyntax.scoped_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Section Row.
Context (G:list formula) (O:parameters) (W:ArithmeticWorkerConstructionSetup.parameters)
 (L:ArithmeticOffsetEnvironmentSetup.parameters) (J:parameters)
 (S Q:ArithmeticTypingOffsetParameters.parameters) (m q k C n D E F:term)
 (IN:derives G (inputs O W L J S Q m q k C n D E F)).
Let FX:=and_left _ _ _ IN.
Let MK:=ArithmeticWorkerConstructionSetup.source_conditions G W (and_left _ _ _ FX).
Let ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m):=ltac:(field FX).
Let HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E):=ltac:(field IN).
Let ENV:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ HE)).
Let NF:=and_left _ _ _ (and_right _ _ _ ENV).
Let CB:=and_right _ _ _ HE.
Let BQ:derives G (Le q m):=ArithmeticCallBounds.forget_successor G q m ltac:(field IN).
Let BE:=ArithmeticFusedClosureBudget.bound G m q E BQ (and_left _ _ _ (and_left _ _ _ HE)).
Definition environment_bound:derives G (Le F (budget m)).
Proof. eapply (ArithmeticFusedClosureBudget.bound G m (Succ q) F);[field IN|].
 eapply ArithmeticFusedClosureBudget.shift;[exact MK|field IN|eapply and_left;eapply and_left;exact HE]. Defined.
Definition replay i A V Z (BI:derives G (Le (Succ i) k))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E A V))
 (SH:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Shift [Zero;V;Z])):
 derives G (And (stored (val m) (Succ q) Z) (And (Le Z (budget m))
 (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero (Succ n) F A Z))).
Proof.
 pose proof (ArithmeticFusedClosureClassifiers.shifted G O (K W) m q k C n E i A V Z MK CB ltac:(field IN) BI LK RV SH) as HZ.
 assert (BK:derives G (Le k (budget m))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C] 0 ltac:(field IN))|].
   eapply transitive;[field IN|apply ArithmeticFusedAtomicAppendBudget.original]. }
 assert (BA:derives G (Le A (budget m))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [C;i;A] 2 LK)|].
   eapply transitive;[field IN|apply ArithmeticFusedAtomicAppendBudget.original]. }
 assert (SC:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Scope [k;A])).
 { eapply ArithmeticLookupScope.scope_lookup;[field IN|exact (original_model G O ltac:(field IN))|exact (original_model G (K W) MK)|field IN|exact LK]. }
 assert (MJ:derives G (conditions J)) by (field ROOM).
 pose proof (ArithmeticModelCarrier.original_fact G (syntax_bound (K W)) (syntax_bound J) (syntax_table (K W)) (syntax_table J)
 ArithmeticCheckerProgram.Shift [Zero;V;Z] ltac:(field ROOM) (original_model G (K W) MK) (original_model G J MJ) SH) as SJ.
 pose proof (ArithmeticModelCarrier.original_fact G (syntax_bound (K W)) (syntax_bound J) (syntax_table (K W)) (syntax_table J)
 ArithmeticCheckerProgram.Scope [k;A] ltac:(field ROOM) (original_model G (K W) MK) (original_model G J MJ) SC) as SA.
 pose proof (ArithmeticFusedFutureEnvironmentStep.restore_zero_shift G W L J m (budget m) n k E F A V Z FX
 (ArithmeticFusedAtomicAppendBudget.zero G J (K W) m ROOM) ltac:(field IN) RV NF ltac:(field IN) SJ SA
 (transitive G (Succ n) m (budget m) ltac:(field IN) (ArithmeticFusedAtomicAppendBudget.original G m)) BK environment_bound BA) as RZ.
 apply and_intro;[exact (and_left _ _ _ HZ)|apply and_intro;[exact (and_right _ _ _ HZ)|exact (and_right _ _ _ RZ)]].
Defined.
Definition at_shift i A V Y Z (BI:derives G (Le (Succ i) k))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E A V))
 (RY:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero (Succ n) F A Y))
 (SH:derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Shift [Zero;V;Z])):
 derives G (stored (val m) (Succ q) Y).
Proof.
 pose proof (replay i A V Z BI LK RV SH) as HZ.
 exact (ArithmeticFusedClosureBudget.equal G (val m) (Succ q) Z Y
 (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K W)) Zero (Succ n) F A Z Y
 (ArithmeticFusedBinderAssembly.functional G (K W) MK) (and_right _ _ _ (and_right _ _ _ HZ)) RY) (and_left _ _ _ HZ)).
Defined.
Definition value_scope A V (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E A V)):
 derives G (ArithmeticCheckerFacts.fact (syntax_table (K W)) (Succ (syntax_bound (K W))) ArithmeticCheckerProgram.Scope [n;V]).
Proof. eapply ArithmeticWorkerBodyRankOneOrigin.scoped;[exact MK|
 exact (ArithmeticJointApplicationBounds.worker_field G (K W) ArithmeticHereditaryProgram.Replace [Zero;n;E;A;V] 1 RV)|
 exact (ArithmeticJointApplicationBounds.worker_field G (K W) ArithmeticHereditaryProgram.Replace [Zero;n;E;A;V] 4 RV)|].
 exact (ArithmeticHereditaryNormal.replace_normal G (K W) Zero n E A V MK RV NF). Defined.
End Row.
Definition with_model G O W L J S Q m q k C n D E F (IN:derives G (inputs O W L J S Q m q k C n D E F)) X (MX:derives G (ArithmeticFusedClosureShiftModels.models (K W) (budget m) X))
 i A V Y (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E A V))
 (RY:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero (Succ n) F A Y)):
 derives G (stored (val m) (Succ q) Y).
Proof.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field IN).
 pose proof (and_right _ _ _ HE) as CB.
 assert (BQ:derives G (Le q m)) by (apply ArithmeticCallBounds.forget_successor;field IN).
 pose proof (ArithmeticFusedClosureShiftModels.value_shift G (K W) (budget m) X MX n V
 (transitive G n m (budget m) (ArithmeticCallBounds.forget_successor G n m ltac:(field IN)) (ArithmeticFusedAtomicAppendBudget.original G m))
 (ArithmeticFusedClosureClassifiers.bound G O (K W) m q k C n E i A V CB BQ BI LK RV) (value_scope G O W L J S Q m q k C n D E F IN A V RV)) as EX.
 pose proof (renaming _ _ Datatypes.S IN) as PI;rewrite inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S BI) as PB.
 pose proof (renaming _ _ Datatypes.S LK) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (renaming _ _ Datatypes.S RV) as PV;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PV.
 pose proof (renaming _ _ Datatypes.S RY) as PY;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PY.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 eapply (at_shift _ (rename_parameters Datatypes.S O) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters Datatypes.S L) (rename_parameters Datatypes.S J)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term m) (shift_term q) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term F)
 (under _ _ _ PI) (shift_term i) (shift_term A) (shift_term V) (shift_term Y) (Var 0));
 [apply under;exact PB|apply under;exact PL|apply under;exact PV|apply under;exact PY|eapply and_left;eapply and_right;apply here].
Defined.
Definition old_value G O W L J S Q m q k C n D E F (IN:derives G (inputs O W L J S Q m q k C n D E F)) i A V Y (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero n E A V))
 (RY:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero (Succ n) F A Y)):
 derives G (stored (val m) (Succ q) Y).
Proof.
 assert (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field (and_left _ _ _ IN)).
 eapply (ArithmeticFusedClosureShiftModels.allocate G J (K W) m (stored (val m) (Succ q) Y) ROOM).
 intros H f mv X MX;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 pose proof (mv _ IN) as PI;rewrite inputs_ren in PI.
 pose proof (mv _ LK) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (mv _ RV) as PV;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PV.
 pose proof (mv _ RY) as PY;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PY.
 eapply (with_model _ (rename_parameters f O) (ArithmeticWorkerConstructionSetup.rename_parameters f W)
 (ArithmeticOffsetEnvironmentSetup.rename_parameters f L) (rename_parameters f J)
 (ArithmeticTypingOffsetParameters.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f F)
 PI X MX (rename_term f i) (rename_term f A) (rename_term f V) (rename_term f Y));
 [exact (mv _ BI)|exact PL|exact PV|exact PY].
Defined.
Definition entry G O W L J S Q m q k C n D E F (IN:derives G (inputs O W L J S Q m q k C n D E F)) i A Y (BI:derives G (Le (Succ i) k)) (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i A))
 (RY:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K W) Zero (Succ n) F A Y)):
 derives G (stored (val m) (Succ q) Y).
Proof.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E)) by (field IN).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ HE))) as ENV.
 pose proof (ArithmeticSupportedEnvironmentSyntax.use_entries G O S Q (K W) (budget m) Zero k C n D Zero k C n D E i A
 (and_right _ _ _ (and_right _ _ _ ENV)) BI LK) as EX.
 pose proof (push 2 (budget m) G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 pose proof (push 2 (budget m) G _ BI) as PB.
 pose proof (push 2 (budget m) G _ LK) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (push 2 (budget m) G _ RY) as PY;unfold raise in PY;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PY.
 eapply (eliminate 2 (budget m));[|exact EX];unfold raise;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren.
 eapply (old_value _ (up_parameters 2 O) (ArithmeticWorkerConstructionSetup.up_parameters 2 W)
 (ArithmeticOffsetEnvironmentSetup.up_parameters 2 L) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 S) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 F)
 (under _ _ _ PI) (up 2 i) (up 2 A) (Var 0) (up 2 Y));
 [apply under;exact PB|apply under;exact PL|eapply and_left;eapply and_right;apply here|apply under;exact PY].
Defined.
Definition all G O W L J S Q m q k C n D E F (IN:derives G (inputs O W L J S Q m q k C n D E F)):derives G (ArithmeticFusedClosureClassifiers.all O (K W) m (Succ q) k C (Succ n) F).
Proof.
 pose (B:=ArithmeticFusedClosureClassifiers.box O (K W)).
 pose proof (push 3 B G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 apply introduce,imp_intro,imp_intro,imp_intro.
 eapply (entry _ (up_parameters 3 O) (ArithmeticWorkerConstructionSetup.up_parameters 3 W)
 (ArithmeticOffsetEnvironmentSetup.up_parameters 3 L) (up_parameters 3 J)
 (ArithmeticTypingOffsetParameters.up_parameters 3 S) (ArithmeticTypingOffsetParameters.up_parameters 3 Q)
 (up 3 m) (up 3 q) (up 3 k) (up 3 C) (up 3 n) (up 3 D) (up 3 E) (up 3 F)
 (under _ _ _ (under _ _ _ (under _ _ _ PI))) (Var 2) (Var 1) (Var 0));
 [do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition transport G O W L J S Q m q k C n D E F
 (FX:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W L J m))
 (MO:derives G (conditions O)) (BO:derives G (Le (syntax_bound O) m))
 (SF:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound (K W))))
 (CX:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]))
 (BN:derives G (Le (Succ n) m)) (BQ:derives G (Le (Succ q) m))
 (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S Q (K W) m q k C n D E))
 (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table (K W)) (Succ (worker_bound (K W))) ArithmeticHereditaryProgram.EnvShift [E;F])):
 derives G (And (ArithmeticFusedClosureShiftEnvironment.result (K W) n k F)
 (And (stored (val m) (Succ q) F) (ArithmeticFusedClosureClassifiers.all O (K W) m (Succ q) k C (Succ n) F))).
Proof.
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions G W (and_left _ _ _ FX)) as MK.
 assert (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K W) m)) by (field FX).
 pose proof (and_left _ _ _ HE) as ST.
 pose proof (and_left _ _ _ (and_right _ _ _ ST)) as ENV.
 assert (BE:derives G (Le E (budget m))) by (eapply ArithmeticFusedClosureBudget.bound;
 [apply ArithmeticCallBounds.forget_successor;exact BQ|eapply and_left;exact ST]).
 assert (BK:derives G (Le k (budget m))).
 { eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C] 0 CX)|].
   exact (transitive G _ _ _ BO (ArithmeticFusedAtomicAppendBudget.original G m)). }
 assert (EN:derives G (ArithmeticFusedClosureShiftEnvironment.result (K W) n k F)).
 { eapply ArithmeticFusedClosureShiftEnvironment.transport;[exact ROOM|].
   unfold ArithmeticFusedClosureShiftEnvironment.data;apply and_intro;
   [exact (transitive G n m (budget m) (ArithmeticCallBounds.forget_successor G n m BN) (ArithmeticFusedAtomicAppendBudget.original G m))|].
   apply and_intro;[exact BK|apply and_intro;[exact BE|apply and_intro;
   [eapply and_left;exact ENV|apply and_intro;[exact SH|apply and_intro;[eapply and_left;eapply and_right;exact ENV|field ST]]]]]. }
 apply and_intro;[exact EN|apply and_intro].
 - eapply ArithmeticFusedClosureBudget.shift;[exact MK|exact SH|eapply and_left;exact ST].
 - apply (all G O W L J S Q m q k C n D E F).
   unfold inputs;do 8 (apply and_intro;[assumption|]);apply and_intro;[eapply and_left;exact EN|exact SH].
Defined.
End ArithmeticFusedClosureClassifierShift.
Print Assumptions ArithmeticFusedClosureClassifierShift.replay.
Print Assumptions ArithmeticFusedClosureClassifierShift.at_shift.
Print Assumptions ArithmeticFusedClosureClassifierShift.all.
Print Assumptions ArithmeticFusedClosureClassifierShift.transport.
