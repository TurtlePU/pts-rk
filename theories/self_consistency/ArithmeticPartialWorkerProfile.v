(** A bounded profile of coded histories over the original seven-rule step
    table. A history is observed up to height H+1, so that an extra step at
    height zero can be detected. The finite table's own carrier is explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
  ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticFormulaActions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticOriginalStepProgram
  ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticWorkerWorkPhase
  ArithmeticBetaPrefix ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeViews
  ArithmeticHeadPathHistorySyntax ArithmeticDigitBounds ArithmeticAdditionCancellation
  ArithmeticSubstitutionModelRecovery ArithmeticRawSingleSubstitution ArithmeticExistingRawSubstitution
  ArithmeticDigitSubstitution.

Module ArithmeticPartialWorkerProfile.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.

(** The rows of [history] query the supplied table at [Context [n;u;v]].
    This is definitionally the fact of ArithmeticOriginalStepProgram. *)
Definition observation M Q n t H V e l L :=
  Imp (Le l (Succ H)) (Imp (history M Q n t e l L) (And (Le l H) (Le e V))).
Definition profile M Q n t H V :=
  And (Le (Succ H) M) (And (Le t M)
     (ArithmeticBoundedQuantifierBlocks.alls 3 (storage M)
       (observation (up 3 M) (up 3 Q) (up 3 n) (up 3 t) (up 3 H) (up 3 V)
         (Var 2) (Var 1) (Var 0)))).

Lemma observation_rename M Q n t H V e l L f :
  rename_formula f (observation M Q n t H V e l L)=
  observation (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t)
    (rename_term f H) (rename_term f V) (rename_term f e) (rename_term f l) (rename_term f L).
Proof. unfold observation; cbn [rename_formula rename_term]; rewrite history_rename; reflexivity. Qed.
Lemma observation_subst M Q n t H V e l L f :
  subst_formula f (observation M Q n t H V e l L)=
  observation (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f t)
    (subst_term f H) (subst_term f V) (subst_term f e) (subst_term f l) (subst_term f L).
Proof. unfold observation; cbn [subst_formula subst_term]; rewrite history_subst; reflexivity. Qed.
Lemma profile_bounded M Q n t H V : bounded (profile M Q n t H V).
Proof.
  unfold profile,observation. apply bounded_and; [constructor|]. apply bounded_and; [constructor|].
  apply alls_bounded,bounded_imp; [constructor|]. apply bounded_imp;
    [apply history_bounded|apply bounded_and;constructor].
Qed.
Lemma profile_rename M Q n t H V f :
  rename_formula f (profile M Q n t H V)=
  profile (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f t)
    (rename_term f H) (rename_term f V).
Proof.
  unfold profile; cbn [rename_formula rename_term].
  rewrite ArithmeticBoundedClauseSyntax.all_block_rename,observation_rename,storage_rename,!up_rename;
    reflexivity.
Qed.

Definition observe G M Q n t H V e l L
  (HP:derives G (profile M Q n t H V)) (BE:derives G (Le e (storage M)))
  (HL:derives G (Le l (Succ H))) (HH:derives G (history M Q n t e l L)) :
  derives G (And (Le l H) (Le e V)).
Proof.
  pose (xs:=fun i:nat=>match i with 0=>L|1=>l|_=>e end).
  assert (B:forall i,i<3->derives G (Le (xs i) (storage M))).
  { intros [|[|[|i]]] I; try lia; unfold xs.
    - exact (ArithmeticNormalHistoryConstructors.table_storage G M Q n t e l L HH).
    - apply ArithmeticNormalHistoryConstructors.length_storage.
      exact (length_bound G M Q n t e l L HH).
    - exact BE. }
  pose proof (ArithmeticUniversalBlocks.assigned 3 G (storage M) _ xs B
    (and_right _ _ _ (and_right _ _ _ HP))) as D.
  rewrite observation_subst,!assign_up in D.
  exact (imp_elim _ _ _ (imp_elim _ _ _ D HL) HH).
Defined.

Definition current G M Q n t H V (HP:derives G (profile M Q n t H V)) : derives G (Le t V).
Proof.
  pose proof (and_left _ _ _ (and_right _ _ _ HP)) as BT.
  exact (and_right _ _ _ (observe G M Q n t H V t Zero t HP
    (ArithmeticNormalHistoryConstructors.length_storage G M t BT) (zero _ _)
    (ArithmeticNormalHistoryConstructors.singleton G M Q n t BT))).
Defined.

Definition after_point G M Q n t u H V e l L
  (HP:derives G (profile M Q n t (Succ H) V))
  (HS:derives G (ArithmeticOriginalStepProgram.fact M Q n t u))
  (BE:derives G (Le e (storage M)))
  (HL:derives G (Le l (Succ H))) (HH:derives G (history M Q n u e l L)) :
  derives G (And (Le l H) (Le e V)).
Proof.
  pose proof (successor_monotone _ _ _ HL) as BL.
  pose proof (ArithmeticNormalHistoryConstructors.extend G M Q n t u e l L HH
    (transitive _ _ _ _ BL (and_left _ _ _ HP)) HS) as HT.
  pose proof (observe G M Q n t (Succ H) V e (Succ l) _ HP BE BL HT) as D.
  apply and_intro; [apply reflects; eapply and_left;exact D|eapply and_right;exact D].
Defined.

Theorem after_step G M Q n t u H V (HP:derives G (profile M Q n t (Succ H) V))
  (HS:derives G (ArithmeticOriginalStepProgram.fact M Q n t u)) :
  derives G (profile M Q n u H V).
Proof.
  apply and_intro; [apply forget_successor; eapply and_left; exact HP|].
  apply and_intro.
  - apply reflects. exact (ArithmeticCheckerFacts.field_bound G Q (Succ M)
      ArithmeticCheckerProgram.Context [n;t;u] 2 HS).
  - pose proof (push 3 (storage M) G _ HP) as PP.
    unfold raise in PP; rewrite profile_rename in PP.
    pose proof (push 3 (storage M) G _ HS) as PS.
    unfold raise in PS; rewrite ArithmeticOriginalStepProgram.fact_rename in PS.
    apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
    eapply after_point; [do 2 apply under; exact PP|do 2 apply under; exact PS| |apply under,here|apply here].
    do 4 apply under. rewrite <- storage_rename.
    replace (rename_term (fun i=>3+i) (storage M)) with
      (shift_term (shift_term (shift_term (storage M)))) by
      (unfold shift_term; rewrite !ArithmeticEquality.rename_term_comp; reflexivity).
    apply here.
Defined.

Definition body_code G M Q n A b u H V
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) H V)) :
  derives G (Le b V).
Proof.
  eapply transitive; [apply forget_successor,(ArithmeticBinaryConstructors.second_bound G TLam A b)|].
  eapply transitive; [apply forget_successor,
    (ArithmeticBinaryConstructors.first_bound G TApp (binary TLam A b) u)|].
  exact (current G M Q n _ H V HP).
Defined.

Theorem beta_phase G M Q n A b u H V r
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) H V)) :
  derives G (Le (Succ (ArithmeticWorkerWorkPhase.substitution V r b))
                (ArithmeticWorkerWorkPhase.application V (Succ r))).
Proof. apply ArithmeticWorkerWorkPhase.beta. exact (body_code G M Q n A b u H V HP). Qed.

Theorem beta_reset G M R m Q n A b u v H V
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) (Succ H) V))
  (HM:derives G (ArithmeticOriginalStepProgram.model M R m Q))
  (HS:derives G (ArithmeticCheckerFacts.fact R m ArithmeticCheckerProgram.Substitute [Zero;u;b;v]))
  (HB:derives G (Le (ArithmeticOriginalStepProgram.query n (ArithmeticBetaPrefix.redex A b u) v) M)) :
  derives G (profile M Q n v H V).
Proof. eapply after_step; [exact HP|eapply ArithmeticOriginalStepProgram.beta;eassumption]. Qed.

(** The two capacities below depend only on the initial parameters. The
    ordinary syntax model constructs the raw contractum from scope. *)
Definition syntax_capacity n V := ArithmeticSubstitutionModelRecovery.size (Add n V).
Definition step_capacity n V W := ArithmeticHeadPathHistorySyntax.limit (Add n (Add V W)).

Definition raw_contractum G M Q n A b u H V W R
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) H V))
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Scope [n;ArithmeticBetaPrefix.redex A b u]))
  (HC:derives G (Le (syntax_capacity n V) W)) :
  derives G (ArithmeticExistingRawSubstitution.result W R Zero u b).
Proof.
  pose proof (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode W R n
    (binary TLam A b) u MR HR) as app_scope.
  pose proof (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n A b
    MR (and_left _ _ _ app_scope)) as lam_scope.
  eapply (ArithmeticRawSingleSubstitution.original_exists G W R (Add n V) n u b);
    [exact MR|exact HC|eapply and_right;exact lam_scope|eapply and_right;exact app_scope| | |].
  - apply ArithmeticAdditionCancellation.extend_right.
  - eapply transitive;[exact (body_code G M Q n A b u H V HP)|apply ArithmeticDigitBounds.extend_left].
  - eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
    eapply transitive;[apply forget_successor,(ArithmeticBinaryConstructors.second_bound G TApp (binary TLam A b) u)|].
    exact (current G M Q n _ H V HP).
Defined.

Definition beta_edge G M Q n A b u v H V W R
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) H V))
  (MQ:derives G (ArithmeticOriginalStepProgram.model M R (Succ W) Q))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v]))
  (HC:derives G (Le (step_capacity n V W) M)) :
  derives G (ArithmeticOriginalStepProgram.fact M Q n (ArithmeticBetaPrefix.redex A b u) v).
Proof.
  eapply ArithmeticOriginalStepProgram.beta; [exact MQ|exact HS|].
  apply (ArithmeticHeadPathHistorySyntax.head_cover G (Add n (Add V W)) M); [exact HC| | |].
  - apply ArithmeticAdditionCancellation.extend_right.
  - eapply transitive;[exact (current G M Q n _ H V HP)|].
    eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
  - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G R (Succ W)
        Substitute [Zero;u;b;v] 3 HS)|].
    eapply transitive;apply ArithmeticDigitBounds.extend_left.
Defined.

Definition reduction_positive G M Q n t u H V
  (HP:derives G (profile M Q n t H V)) (HS:derives G (ArithmeticOriginalStepProgram.fact M Q n t u)) :
  derives G (Le (Succ Zero) H).
Proof.
  pose proof (reflects _ _ _ (ArithmeticCheckerFacts.field_bound G Q (Succ M) Context [n;t;u] 2 HS)) as BU.
  pose proof (successor_monotone _ _ _ (zero G H)) as BH.
  pose proof (ArithmeticNormalHistoryConstructors.extend G M Q n t u u Zero u
    (ArithmeticNormalHistoryConstructors.singleton G M Q n u BU)
    (transitive _ _ _ _ BH (and_left _ _ _ HP)) HS) as HH.
  eapply and_left;exact (observe G M Q n t H V u (Succ Zero) _ HP
    (ArithmeticNormalHistoryConstructors.length_storage G M u BU) BH HH).
Defined.

Definition reset_point M Q n u H V W R b v :=
  And (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v])
      (profile M Q n v H V).
Definition reset M Q n u H V W R b := BEx W
  (reset_point (shift_term M) (shift_term Q) (shift_term n) (shift_term u) (shift_term H)
    (shift_term V) (shift_term W) (shift_term R) (shift_term b) (Var 0)).

Lemma profile_subst M Q n t H V f :
  subst_formula f (profile M Q n t H V)=profile (subst_term f M) (subst_term f Q)
    (subst_term f n) (subst_term f t) (subst_term f H) (subst_term f V).
Proof.
  unfold profile;cbn [subst_formula subst_term].
  rewrite ArithmeticUniversalBlocks.block_subst,observation_subst,storage_subst,
    !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma reset_point_subst M Q n u H V W R b v f :
  subst_formula f (reset_point M Q n u H V W R b v)=
  reset_point (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f u)
    (subst_term f H) (subst_term f V) (subst_term f W) (subst_term f R) (subst_term f b) (subst_term f v).
Proof. unfold reset_point;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,profile_subst;reflexivity. Qed.
Lemma reset_rename M Q n u H V W R b f :
  rename_formula f (reset M Q n u H V W R b)=reset (rename_term f M) (rename_term f Q)
    (rename_term f n) (rename_term f u) (rename_term f H) (rename_term f V)
    (rename_term f W) (rename_term f R) (rename_term f b).
Proof.
  unfold reset,BEx,reset_point;cbn [rename_formula].
  rewrite ArithmeticCheckerFacts.fact_rename,profile_rename;cbn [map rename_term]; rewrite !rename_shift;reflexivity.
Qed.

Theorem scoped_beta_reset G M Q n A b u H V W R
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) (Succ H) V))
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (MQ:derives G (ArithmeticOriginalStepProgram.model M R (Succ W) Q))
  (HR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Scope [n;ArithmeticBetaPrefix.redex A b u]))
  (HC:derives G (Le (syntax_capacity n V) W))
  (HM:derives G (Le (step_capacity n V W) M)) : derives G (reset M Q n u H V W R b).
Proof.
  eapply ex_elim; [exact (raw_contractum G M Q n A b u (Succ H) V W R HP MR HR HC)|].
  pose proof (renaming _ _ S HP) as PP;rewrite profile_rename,ArithmeticBetaPrefix.redex_rename in PP.
  pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ.
  pose proof (renaming _ _ S HM) as PM;cbn [rename_formula] in PM;
    unfold step_capacity in PM;rewrite ArithmeticHeadPathHistorySyntax.limit_rename in PM.
  unfold shift_formula;rewrite reset_rename.
  apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula]; rewrite reset_point_subst,!instantiate_shift_term.
  apply and_intro;[eapply and_left;apply here|].
  apply and_intro;[eapply and_right;apply here|].
  eapply after_step;[apply under;exact PP|].
  eapply beta_edge;[apply under;exact PP|apply under;exact PQ|eapply and_right;apply here|apply under;exact PM].
Qed.

Theorem scoped_beta_positive G M Q n A b u H V W R
  (HP:derives G (profile M Q n (ArithmeticBetaPrefix.redex A b u) H V))
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (MQ:derives G (ArithmeticOriginalStepProgram.model M R (Succ W) Q))
  (HR:derives G (ArithmeticCheckerFacts.fact R (Succ W) Scope [n;ArithmeticBetaPrefix.redex A b u]))
  (HC:derives G (Le (syntax_capacity n V) W))
  (HM:derives G (Le (step_capacity n V W) M)) : derives G (Le (Succ Zero) H).
Proof.
  eapply ex_elim; [exact (raw_contractum G M Q n A b u H V W R HP MR HR HC)|].
  pose proof (renaming _ _ S HP) as PP;rewrite profile_rename,ArithmeticBetaPrefix.redex_rename in PP.
  pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ.
  pose proof (renaming _ _ S HM) as PM;cbn [rename_formula] in PM;
    unfold step_capacity in PM;rewrite ArithmeticHeadPathHistorySyntax.limit_rename in PM.
  eapply reduction_positive;[apply under;exact PP|].
  eapply beta_edge;[apply under;exact PP|apply under;exact PQ|eapply and_right;apply here|apply under;exact PM].
Qed.

(** Closed EA deduction of the existential reset, on arbitrary coded inputs. *)
Definition reset_sentence := ArithmeticQuantifierBlocks.alls 10
  (let M:=Var 9 in let Q:=Var 8 in let n:=Var 7 in let A:=Var 6 in let b:=Var 5 in
   let u:=Var 4 in let H:=Var 3 in let V:=Var 2 in let W:=Var 1 in let R:=Var 0 in
   let t:=ArithmeticBetaPrefix.redex A b u in
   Imp (profile M Q n t (Succ H) V)
   (Imp (ArithmeticCheckerFacts.model W R (Succ W))
   (Imp (ArithmeticOriginalStepProgram.model M R (Succ W) Q)
   (Imp (ArithmeticCheckerFacts.fact R (Succ W) Scope [n;t])
   (Imp (Le (syntax_capacity n V) W) (Imp (Le (step_capacity n V W) M)
        (reset M Q n u H V W R b))))))).
Theorem universal_reset : derives [] reset_sentence.
Proof.
  do 10 apply all_intro; do 6 apply imp_intro. eapply scoped_beta_reset;
    [do 5 apply under|do 4 apply under|do 3 apply under|do 2 apply under|apply under|]; apply here.
Qed.

End ArithmeticPartialWorkerProfile.
Print Assumptions ArithmeticPartialWorkerProfile.profile_bounded.
Print Assumptions ArithmeticPartialWorkerProfile.current.
Print Assumptions ArithmeticPartialWorkerProfile.after_step.
Print Assumptions ArithmeticPartialWorkerProfile.beta_phase.
Print Assumptions ArithmeticPartialWorkerProfile.beta_reset.
Print Assumptions ArithmeticPartialWorkerProfile.scoped_beta_reset.
Print Assumptions ArithmeticPartialWorkerProfile.scoped_beta_positive.
Print Assumptions ArithmeticPartialWorkerProfile.universal_reset.
