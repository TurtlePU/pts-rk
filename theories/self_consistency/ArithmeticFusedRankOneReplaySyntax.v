(** A single quantitative frame for every source subterm of a rank-one run.
    The binder clock counts only original syntax edges. Computed siblings use
    the independent rank-one code bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticJointApplicationBounds ArithmeticScopePolynomialRecovery
 ArithmeticScopeCarrier ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameActions ArithmeticFusedZeroSelection ArithmeticFusedRankOneEnvironmentReplay
 ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneOrigin ArithmeticFusedRankOneResetReplay ArithmeticFusedRankOneApplyReplay
 ArithmeticEnvironmentLiftBudget ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticDigitSubstitution ArithmeticFusedClosureShiftPrice.
Module ArithmeticFusedRankOneReplaySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition visible m:=ArithmeticFusedZeroBinderBudget.data m m.
Definition computed m:=ArithmeticWorkerBodyRankOneResult.code (visible m).
Definition sibling m:=Add (visible m) (computed m).
Definition cost m:=let a:=visible m in let b:=sibling m in ArithmeticFusedZeroSelection.sum
 [ArithmeticFusedRankOneEnvironmentReplay.cost a;ArithmeticFusedClosureShiftPrice.cost (ArithmeticFusedRankOneResetReplay.width b);ArithmeticFusedRankOneResetReplay.cost b;ArithmeticFusedRankOneApplyReplay.head b;
 ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit a);invoke Natural [a;a];query Replace [Succ Zero;a;a;a;computed m]].
Definition room S N m:=And (conditions S) (And (conditions N) (And (Le (syntax_bound N) (syntax_bound S)) (And (Le (worker_bound N) (worker_bound S))
 (And (Le (cost m) (syntax_bound N)) (And (Le (cost m) (worker_bound N)) (Le (cost m) (normal_bound N))))))).
Definition models S N m T:=And (room S N m) (ArithmeticFusedRankOneEnvironmentReplay.table N (visible m) T).
Definition source S m t d n k E v:=And (Le (Add t d) m) (And (ArithmeticFusedZeroBinderBudget.profile m d n k E)
 (And (scoped S n k E) (And (ArithmeticHereditaryNormalSyntax.environment S n E)
 (And (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;t]) (replaced S (Succ Zero) n E t v))))).
Definition point S N m t d n k E v:=Imp (source S m t d n k E v) (replaced N (Succ Zero) n E t v).
Definition box S m:=Add m (worker_bound S).
Definition row S N m t:=alls 5 (box S m) (point (up_parameters 5 S) (up_parameters 5 N) (up 5 m) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property S N m:=row (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term m) (Var 0).
Lemma visible_ren m f:rename_term f (visible m)=visible (rename_term f m).
Proof. unfold visible,ArithmeticFusedZeroBinderBudget.data;cbn [rename_term];rewrite ArithmeticEnvironmentLiftBudget.budget_rename;reflexivity. Qed.
Lemma computed_ren m f:rename_term f (computed m)=computed (rename_term f m).
Proof. unfold computed;rewrite ArithmeticWorkerBodyRankOneResult.code_rename,visible_ren;reflexivity. Qed.
Lemma sibling_ren m f:rename_term f (sibling m)=sibling (rename_term f m).
Proof. unfold sibling;cbn [rename_term];rewrite visible_ren,computed_ren;reflexivity. Qed.
Lemma cost_ren m f:rename_term f (cost m)=cost (rename_term f m).
Proof. unfold cost;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticFusedRankOneEnvironmentReplay.cost_ren,ArithmeticFusedClosureShiftPrice.cost_ren,ArithmeticFusedRankOneResetReplay.width_ren,ArithmeticFusedRankOneResetReplay.cost_ren,
 ArithmeticFusedRankOneApplyReplay.head_ren,ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;unfold query;rewrite !ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite visible_ren,sibling_ren,computed_ren;reflexivity. Qed.
Lemma room_ren S N m f:rename_formula f (room S N m)=room (rename_parameters f S) (rename_parameters f N) (rename_term f m).
Proof. unfold room;cbn [rename_formula];rewrite !conditions_rename,cost_ren;reflexivity. Qed.
Lemma models_ren S N m T f:rename_formula f (models S N m T)=models (rename_parameters f S) (rename_parameters f N) (rename_term f m) (rename_term f T).
Proof. unfold models;cbn [rename_formula];rewrite room_ren,ArithmeticFusedRankOneEnvironmentReplay.table_ren,visible_ren;reflexivity. Qed.
Lemma source_ren S m t d n k E v f:rename_formula f (source S m t d n k E v)=source (rename_parameters f S) (rename_term f m) (rename_term f t)
 (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f v).
Proof. unfold source;cbn [rename_formula];rewrite ArithmeticFusedZeroFrameActions.profile_ren,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 ArithmeticCheckerFacts.fact_rename,replaced_rename;reflexivity. Qed.
Lemma source_sub S m t d n k E v f:subst_formula f (source S m t d n k E v)=source (subst_parameters f S) (subst_term f m) (subst_term f t)
 (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f v).
Proof. unfold source;cbn [subst_formula];rewrite ArithmeticFusedZeroFrameActions.profile_sub,scoped_subst,ArithmeticHereditaryNormalSyntax.environment_subst,
 ArithmeticCheckerFacts.fact_subst,replaced_subst;reflexivity. Qed.
Lemma row_bounded S N m t:bounded (row S N m t).
Proof. apply alls_bounded,bounded_imp;[|apply replaced_bounded]. unfold source,ArithmeticFusedZeroBinderBudget.profile,ArithmeticEnvironmentLiftBudget.result,ArithmeticPairEnvelope.envelope.
 repeat first [apply bounded_and|apply scoped_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply replaced_bounded|constructor]. Qed.
Lemma row_ren S N m t f:rename_formula f (row S N m t)=row (rename_parameters f S) (rename_parameters f N) (rename_term f m) (rename_term f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;unfold point;cbn [rename_formula];rewrite source_ren,replaced_rename,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub S N m t f:subst_formula f (row S N m t)=row (subst_parameters f S) (subst_parameters f N) (subst_term f m) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst;unfold point;cbn [subst_formula];rewrite source_sub,replaced_subst,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma property_inst S N m t:inst t (property S N m)=row S N m t.
Proof. unfold property,inst;rewrite row_sub,!parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma past_property S N m:ArithmeticInductionSyntax.past (property S N m)=ArithmeticInductionSyntax.before
 (property (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term m)) (Var 0).
Proof. unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert,property;rewrite row_ren,!parameters_shift,rename_shift;reflexivity. Qed.
Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Ltac pay X:=eapply transitive;[|exact X];unfold cost;ArithmeticFusedZeroSelection.pick.
Definition fields G S m t d n k E v (H:derives G (source S m t d n k E v)):
 derives G (And (Le n (visible m)) (And (Le k (visible m)) (And (Le E (visible m)) (Le t (visible m))))).
Proof.
 eapply (ArithmeticFusedZeroBinderBudget.fields G m m d);[get H|eapply transitive;[apply ArithmeticDigitBounds.extend_left|get H]|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|get H]].
Defined.
Definition bound G S m t d n k E v (MS:derives G (conditions S)) (H:derives G (source S m t d n k E v)):derives G (Le v (computed m)).
Proof.
 assert (R:derives G (replaced S (Succ Zero) n E t v)) by (get H).
 pose proof (ArithmeticHereditaryNormal.replace_normal G S (Succ Zero) n E t v MS R ltac:(get H)) as NF.
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G S n v MS (ArithmeticJointApplicationBounds.worker_field G S Replace [Succ Zero;n;E;t;v] 1 R)
 (ArithmeticJointApplicationBounds.worker_field G S Replace [Succ Zero;n;E;t;v] 4 R) NF) as SC.
 pose proof (fields _ _ _ _ _ _ _ _ _ H) as F.
 eapply (ArithmeticFusedRankOneReplaceBound.bound G _ _ _ _ (visible m) n k E t v).
 apply and_intro;[exact (original_model _ _ MS)|apply and_intro;[exact (worker_model _ _ MS)|]].
 apply and_intro;[get H|apply and_intro;[exact SC|apply and_intro;[get H|apply and_intro;[get F|apply and_intro;[get F|apply and_intro;[get F|exact R]]]]]].
Defined.
Definition head G S N m T t d n k E v (M:derives G (models S N m T)) (H:derives G (source S m t d n k E v)):
 derives G (Le (query Replace [Succ Zero;n;E;t;v]) (worker_bound N)).
Proof. pose proof (and_left _ _ _ M) as R. assert (CW:derives G (Le (cost m) (worker_bound N))) by (get R).
 pose proof (fields _ _ _ _ _ _ _ _ _ H) as F.
 pose proof (bound _ _ _ _ _ _ _ _ _ ltac:(get R) H) as B.
 eapply transitive with (t:=query Replace [Succ Zero;visible m;visible m;visible m;computed m]);[|pay CW].
 unfold query,invoke;repeat first [assumption|apply reflexive|get F|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition move G m t d a (K:derives G (Le (Add t d) m)) (C:derives G (Le (Succ a) t)):derives G (Le (Add a d) m).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;apply ArithmeticCallBounds.forget_successor;exact C|exact K]. Defined.
Definition enter G m t d a (K:derives G (Le (Add t d) m)) (C:derives G (Le (Succ a) t)):derives G (Le (Add a (Succ d)) m).
Proof. eapply transitive;[|exact K]. eapply left_equality;[|exact (ArithmeticAdditionOrder.left_monotone G (Succ a) t d C)].
 eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,arithmetic,addition_successor].
Defined.
Definition environment G S N m T (M:derives G (models S N m T)):derives G (ArithmeticFusedRankOneEnvironmentReplay.models S N (visible m) T).
Proof. pose proof (and_left _ _ _ M) as R. assert (CS:derives G (Le (cost m) (syntax_bound N))) by (get R).
 assert (CW:derives G (Le (cost m) (worker_bound N))) by (get R).
 apply and_intro;[get R|apply and_intro;[get R|apply and_intro;[get R|apply and_intro;[get R|apply and_intro;[pay CS|apply and_intro;[pay CW|eapply and_right;exact M]]]]]].
Defined.
Definition use_row G S N m t d n k E v (P:derives G (row S N m t)) (H:derives G (source S m t d n k E v)):
 derives G (replaced N (Succ Zero) n E t v).
Proof. pose (z:=fun j=>match j with 0=>v|1=>E|2=>k|3=>n|_=>d end).
 assert (R:derives G (replaced S (Succ Zero) n E t v)) by (get H). assert (ES:derives G (scoped S n k E)) by (get H).
 assert (B:forall j,j<5->derives G (Le (z j) (box S m))).
 { intros [|[|[|[|[|j]]]]] L;try lia;unfold z,box.
   - eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G S Replace [Succ Zero;n;E;t;v] 4 R)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G S Replace [Succ Zero;n;E;t;v] 2 R)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G S EnvScope [n;k;E] 1 ES)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (ArithmeticJointApplicationBounds.worker_field G S Replace [Succ Zero;n;E;t;v] 1 R)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive with (t:=m);[eapply transitive with (t:=Add t d);[apply ArithmeticDigitBounds.extend_left|get H]|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 _ _ _ z B P) as J;unfold point in J;cbn [subst_formula] in J;rewrite source_sub,replaced_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up in J.
 exact (imp_elim _ _ _ J H).
Defined.
Definition prior G S N m t a (I:derives G (ArithmeticInductionSyntax.before (property S N m) t)) (C:derives G (Le (Succ a) t)):derives G (row S N m a).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ _ _ I C) as A;rewrite property_inst in A;exact A. Defined.
End ArithmeticFusedRankOneReplaySyntax.
Print Assumptions ArithmeticFusedRankOneReplaySyntax.bound.
Print Assumptions ArithmeticFusedRankOneReplaySyntax.head.
