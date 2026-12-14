(** Transport a bounded history through either operand of a coded product.
    The codomain's transitions use the successor binder depth. Each
    translated row is introduced in the actual larger original-step model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution
 ArithmeticBoundedDigits ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticStandardProgressSetup
 ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryConstructors ArithmeticNormalHistoryNodeSyntax
 ArithmeticPartialWorkerProfile ArithmeticLambdaWorkerProfile ArithmeticCallBounds ArithmeticHeadPathHistorySyntax
 ArithmeticStandardBetaBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticFactTransport.
Module ArithmeticProductExposureProfile.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits.ArithmeticBoundedDigits
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticOriginalStepProgram.ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticPartialWorkerProfile.ArithmeticPartialWorkerProfile ArithmeticLambdaWorkerProfile.ArithmeticLambdaWorkerProfile
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

Inductive side := Domain | Codomain.
Definition depth s n := match s with Domain=>n | Codomain=>Succ n end.
Definition wrap s c x := match s with Domain=>binary TPi x c | Codomain=>binary TPi c x end.
Lemma wrap_rename s c x f : rename_term f (wrap s c x)=wrap s (rename_term f c) (rename_term f x).
Proof. destruct s;apply binary_rename. Qed.
Lemma wrap_subst s c x f : subst_term f (wrap s c x)=wrap s (subst_term f c) (subst_term f x).
Proof. destruct s;reflexivity. Qed.
Lemma depth_rename s n f : rename_term f (depth s n)=depth s (rename_term f n).
Proof. destruct s;reflexivity. Qed.
Definition digits W:=Exp (width W).
Definition seed W n c:=Add n (Add c W).
Definition argument_limit W n c:=Add (seed W n c) (binary TPi (seed W n c) (seed W n c)).
Definition capacity W n c:=ArithmeticHeadPathHistorySyntax.limit (argument_limit W n c).
Lemma capacity_rename W n c f : rename_term f (capacity W n c)=
 capacity (rename_term f W) (rename_term f n) (rename_term f c).
Proof. unfold capacity,argument_limit;rewrite ArithmeticHeadPathHistorySyntax.limit_rename;
 cbn [rename_term];rewrite binary_rename;reflexivity. Qed.
Definition digit_bound G W L i x (HD:derives G (digitF L (width W) i x)) : derives G (Le x (digits W)).
Proof. exact (ArithmeticNormalHistoryNodeSyntax.digit_range G L (width W) i x HD). Defined.
Definition small_seed G W n c : derives G (Le W (seed W n c)).
Proof. eapply transitive;apply extend_left. Defined.
Definition wrapped_bound G s W n c x (BX:derives G (Le x W)) :
 derives G (Le (wrap s c x) (argument_limit W n c)).
Proof.
  assert (BC:derives G (Le c (seed W n c))) by (eapply transitive;[apply extend_right|apply extend_left]).
  assert (XB:derives G (Le x (seed W n c))) by (eapply transitive;[exact BX|apply small_seed]).
  eapply transitive;[|apply extend_left];destruct s;apply ArithmeticStandardBetaBounds.binary_monotone;assumption.
Defined.
Definition small_limit G W n c : derives G (Le W (argument_limit W n c)).
Proof. eapply transitive;[apply small_seed|apply extend_right]. Defined.
Definition lift_edge G s W T M Q R m n c x y
 (MW:derives G (model W R m T)) (MM:derives G (model M R m Q))
 (BC:derives G (Le (capacity W n c) M)) (HS:derives G (fact W T (depth s n) x y)) :
 derives G (fact M Q n (wrap s c x) (wrap s c y)).
Proof.
  pose proof (ArithmeticHeadPathHistorySyntax.source_cover G (argument_limit W n c) M BC) as cap.
  pose proof (transitive _ _ _ _ (small_limit G W n c) cap) as WM.
  pose proof (ArithmeticRelativeModelCarrier.included_models G program W M R m R m T Q WM
    (reflexive G m) (ArithmeticStandardProgressSetup.included_identity G R m) MW MM) as inc.
  assert (HS':derives G (fact M Q (depth s n) x y)).
  { apply and_intro;[eapply transitive;[eapply and_left;exact HS|apply successor_monotone;exact WM]|].
    eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|eapply and_left;exact HS|eapply and_right;exact HS]. }
  assert (head:derives G (Le (query n (wrap s c x) (wrap s c y)) M)).
  { apply (ArithmeticHeadPathHistorySyntax.head_cover G (argument_limit W n c) M);[exact BC| | |].
    - eapply transitive;apply extend_right.
    - apply wrapped_bound,reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) Context [depth s n;x;y] 1 HS).
    - apply wrapped_bound,reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) Context [depth s n;x;y] 2 HS). }
  destruct s;[eapply (ArithmeticOriginalStepProgram.left G PiNode)|eapply (ArithmeticOriginalStepProgram.right G PiNode)];eassumption.
Defined.

(** f contains the two step carriers/tables, ambient depth, the fixed
    operand, input digit table, history length and its endpoint, in order. *)
Definition ready s (f:nat->term) R m :=
 And (model (f 0) R m (f 1)) (And (model (f 2) R m (f 3))
 (And (Le (capacity (f 0) (f 4) (f 5)) (f 2))
 (And (Le (f 7) (f 0)) (And (digitF (f 6) (width (f 0)) Zero (f 8))
 (And (Le (f 8) (f 0)) (rows (f 0) (f 1) (depth s (f 4)) (f 6) (f 7))))))).
Definition mapped s (f:nat->term) x i :=
 prefix (f 2) (f 3) (f 4) (wrap s (f 5) x) (wrap s (f 5) (f 8)) i.
Definition observation s f i x := Imp (digitF (f 6) (width (f 0)) i x) (mapped s f x i).
Definition at_time s f i := Imp (Le i (f 7)) (ArithmeticBoundedQuantifierBlocks.alls 1 (digits (f 0))
  (observation s (fun k=>up 1 (f k)) (up 1 i) (Var 0))).
Definition property s f := at_time s (fun k=>shift_term (f k)) (Var 0).

Lemma ready_rename s f R m rho : rename_formula rho (ready s f R m)=
 ready s (fun k=>rename_term rho (f k)) (rename_term rho R) (rename_term rho m).
Proof. unfold ready;cbn [rename_formula];rewrite !model_rename,capacity_rename,bounded_digit_rename,rows_rename,depth_rename;reflexivity. Qed.
Lemma mapped_rename s f x i rho : rename_formula rho (mapped s f x i)=
 mapped s (fun k=>rename_term rho (f k)) (rename_term rho x) (rename_term rho i).
Proof. unfold mapped;rewrite prefix_rename,!wrap_rename;reflexivity. Qed.
Lemma mapped_subst s f x i rho : subst_formula rho (mapped s f x i)=
 mapped s (fun k=>subst_term rho (f k)) (subst_term rho x) (subst_term rho i).
Proof.
 unfold mapped,prefix,BEx;cbn [subst_formula];rewrite history_subst;cbn [subst_term lift_subst];
 rewrite !lift_shift,!wrap_subst;reflexivity.
Qed.
Lemma observation_rename s f i x rho : rename_formula rho (observation s f i x)=
 observation s (fun k=>rename_term rho (f k)) (rename_term rho i) (rename_term rho x).
Proof. unfold observation;cbn [rename_formula];rewrite bounded_digit_rename,mapped_rename;reflexivity. Qed.
Lemma observation_subst s f i x rho : subst_formula rho (observation s f i x)=
 observation s (fun k=>subst_term rho (f k)) (subst_term rho i) (subst_term rho x).
Proof. unfold observation;cbn [subst_formula];rewrite bounded_digit_subst,mapped_subst;reflexivity. Qed.
Lemma at_rename s f i rho : rename_formula rho (at_time s f i)=
 at_time s (fun k=>rename_term rho (f k)) (rename_term rho i).
Proof. unfold at_time;cbn [rename_formula];rewrite all_block_rename,observation_rename,up_rename.
 unfold observation,mapped;rewrite !up_rename;reflexivity. Qed.
Lemma at_subst s f i rho : subst_formula rho (at_time s f i)=
 at_time s (fun k=>subst_term rho (f k)) (subst_term rho i).
Proof. unfold at_time;cbn [subst_formula];rewrite ArithmeticUniversalBlocks.block_subst,observation_subst,lifted_up.
 unfold observation,mapped;rewrite !lifted_up;reflexivity. Qed.
Lemma at_bounded s f i : bounded (at_time s f i).
Proof. apply bounded_imp;[constructor|]. apply alls_bounded,bounded_imp;[apply digit_bounded|].
 apply bounded_ex,history_bounded. Qed.
Lemma prop_inst s f i : inst i (property s f)=at_time s f i.
Proof. unfold property,inst;rewrite at_subst;unfold at_time,observation,mapped;cbn beta;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma prop_next s f : subst_formula next_subst (property s f)=
 at_time s (fun k=>shift_term (f k)) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst;unfold at_time,observation,mapped;cbn beta;rewrite !next_shift;reflexivity. Qed.

Definition use_at G s f i x (HA:derives G (at_time s f i)) (BI:derives G (Le i (f 7)))
 (HD:derives G (digitF (f 6) (width (f 0)) i x)) : derives G (mapped s f x i).
Proof.
 pose proof (imp_elim _ _ _ HA BI) as H.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G (digits (f 0)) _ (fun _=>x)
   (fun _ _=>digit_bound _ _ _ _ _ HD) H) as D.
 rewrite observation_subst,!ArithmeticLocalAssignments.assign_up in D.
 unfold observation,mapped in D;rewrite !ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ D HD).
Defined.

Definition state_size G s f R m (HR:derives G (ready s f R m)) : derives G (Le (f 0) (f 2)).
Proof.
 eapply transitive;[apply (small_limit G _ (f 4) (f 5))|].
 eapply ArithmeticHeadPathHistorySyntax.source_cover;eapply and_left;do 2 eapply and_right;exact HR.
Defined.
Definition root_digit G s f R m (HR:derives G (ready s f R m)) :
 derives G (digitF (f 6) (width (f 0)) Zero (f 8)).
Proof. eapply and_left;do 4 eapply and_right;exact HR. Defined.
Definition all_rows G s f R m (HR:derives G (ready s f R m)) :
 derives G (rows (f 0) (f 1) (depth s (f 4)) (f 6) (f 7)).
Proof. do 6 eapply and_right;exact HR. Defined.
Definition mapped_source G s f x y i (E:derives G (Eq x y)) (H:derives G (mapped s f x i)) :
 derives G (mapped s f y i).
Proof.
 pose proof (eq_subst G x y (mapped s (fun k=>shift_term (f k)) (Var 0) (shift_term i))) as D.
 unfold inst in D;rewrite !mapped_subst,!instantiate_shift_term in D.
 unfold mapped in D;rewrite !instantiate_shift_term in D;exact (D E H).
Defined.

Definition base_value G s f R m x (HR:derives G (ready s f R m))
 (HD:derives G (digitF (f 6) (width (f 0)) Zero x)) : derives G (mapped s f x Zero).
Proof.
 pose proof (root_digit G s f R m HR) as DE.
 eapply mapped_source;[exact (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ DE HD)|].
 eapply ArithmeticLambdaWorkerProfile.prefix_value,ArithmeticNormalHistoryConstructors.singleton.
 eapply transitive;[apply (wrapped_bound G s (f 0) (f 4) (f 5));eapply and_left;do 5 eapply and_right;exact HR|].
 eapply ArithmeticHeadPathHistorySyntax.source_cover;eapply and_left;do 2 eapply and_right;exact HR.
Defined.

Definition base G s f R m (HR:derives G (ready s f R m)) : derives G (at_time s f Zero).
Proof.
 apply imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose proof (push 1 (digits (f 0)) _ _ (under _ (Le Zero (f 7)) _ HR)) as P.
 unfold raise in P;rewrite ready_rename in P.
 eapply (base_value _ s (fun k=>up 1 (f k)) (up 1 R) (up 1 m) (Var 0));[apply under;exact P|apply here].
Defined.

Definition extend_prefix G M Q n t u e a (HP:derives G (prefix M Q n u e a))
 (BL:derives G (Le (Succ a) M)) (HS:derives G (fact M Q n t u)) : derives G (prefix M Q n t e (Succ a)).
Proof.
 pose proof (renaming _ _ S HS) as PS;rewrite fact_rename in PS.
 pose proof (renaming _ _ S BL) as PL;cbn [rename_formula rename_term] in PL.
 eapply ex_elim;[exact HP|]. unfold shift_formula;rewrite prefix_rename.
 eapply ArithmeticLambdaWorkerProfile.prefix_value. eapply ArithmeticNormalHistoryConstructors.extend;
 [eapply and_right;apply here|apply under;exact PL|apply under;exact PS].
Defined.

Definition next_pair G s f R m i x y z (HR:derives G (ready s f R m))
 (BI:derives G (Le (Succ i) (f 7))) (HA:derives G (at_time s f i))
 (DX:derives G (digitF (f 6) (width (f 0)) (Succ i) x))
 (HP:derives G (pair (f 0) (f 1) (depth s (f 4)) (f 6) i y z)) :
 derives G (mapped s f x (Succ i)).
Proof.
 pose proof (use_at G s f i z HA (ArithmeticCallBounds.forget_successor _ _ _ BI)
   (and_left _ _ _ (and_right _ _ _ HP))) as prior.
 eapply mapped_source;[eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply and_left;exact HP|exact DX]|].
 unfold mapped in prior|-*. eapply extend_prefix;[exact prior| |].
 - eapply transitive;[exact BI|]. eapply transitive;[eapply and_left;do 3 eapply and_right;exact HR|
     exact (state_size G s f R m HR)].
 - eapply (lift_edge G s (f 0) (f 1) (f 2) (f 3) R m (f 4) (f 5));
   [eapply and_left;exact HR|eapply and_left;eapply and_right;exact HR|
    eapply and_left;do 2 eapply and_right;exact HR|do 2 eapply and_right;exact HP].
Defined.

Definition next_value G s f R m i x (HR:derives G (ready s f R m))
 (BI:derives G (Le (Succ i) (f 7))) (HA:derives G (at_time s f i))
 (DX:derives G (digitF (f 6) (width (f 0)) (Succ i) x)) : derives G (mapped s f x (Succ i)).
Proof.
 pose proof (ArithmeticNormalHistoryRows.use_rows _ _ _ _ _ _ _ (all_rows G s f R m HR) BI) as D.
 pose proof (push 2 (f 0) G _ HR) as PR;unfold raise in PR;rewrite ready_rename in PR.
 pose proof (push 2 (f 0) G _ BI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 pose proof (push 2 (f 0) G _ HA) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 2 (f 0) G _ DX) as PX;unfold raise in PX;rewrite bounded_digit_rename,width_rename in PX.
 unfold ArithmeticNormalHistorySyntax.row in D;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
 unfold raise;rewrite mapped_rename.
 eapply (next_pair _ s (fun k=>up 2 (f k)) (up 2 R) (up 2 m) (up 2 i) (up 2 x) (Var 1) (Var 0));
 [apply under;exact PR|apply under;exact PI|apply under;exact PA|apply under;exact PX|].
 unfold up;rewrite <-depth_rename;apply here.
Defined.

Definition advance G s f R m i (HR:derives G (ready s f R m))
 (HA:derives G (at_time s f i)) : derives G (at_time s f (Succ i)).
Proof.
 apply imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 set (G':=Le (Succ i) (f 7)::G).
 pose proof (push 1 (digits (f 0)) G' _ (under _ _ _ HR)) as PR;unfold raise in PR;rewrite ready_rename in PR.
 pose proof (push 1 (digits (f 0)) G' _ (under _ _ _ HA)) as PA;unfold raise in PA;rewrite at_rename in PA.
 pose proof (push 1 (digits (f 0)) G' _ (here G (Le (Succ i) (f 7)))) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 eapply (next_value _ s (fun k=>up 1 (f k)) (up 1 R) (up 1 m) (up 1 i) (Var 0));
 [apply under;exact PR|apply under;exact PI|apply under;exact PA|apply here].
Defined.
Definition all_times G s f R m (HR:derives G (ready s f R m)) : derives G (All (property s f)).
Proof.
 apply induct;[apply at_bounded|rewrite prop_inst;exact (base G s f R m HR)|].
 pose proof (renaming _ _ S HR) as PR;rewrite ready_rename in PR.
 apply all_intro,imp_intro;rewrite prop_next.
 eapply advance;[apply under;exact PR|apply here].
Defined.

Definition row_endpoint G W T n L a e
 (D:derives G (digitF L (width W) a e)) (HR:derives G (ArithmeticNormalHistorySyntax.row W T n L a)) :
 derives G (Le e W).
Proof.
 pose proof (push 2 W G _ D) as PD;unfold raise in PD;rewrite bounded_digit_rename,width_rename in PD.
 unfold ArithmeticNormalHistorySyntax.row in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (here _ _ : derives C (pair (up 2 W) (up 2 T) (up 2 n) (up 2 L) (up 2 a) (Var 1) (Var 0))) as V end.
 eapply left_equality;[eapply ArithmeticNormalHistoryTraversal.digit_unique;
   [eapply and_left;eapply and_right;exact V|apply under;exact PD]|].
 apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (up 2 T) (Succ (up 2 W))
    Context [up 2 n;Var 1;Var 0] 2 (and_right _ _ _ (and_right _ _ _ V))).
Defined.

Definition endpoint G W T n t e l L (BT:derives G (Le t W))
 (HH:derives G (history W T n t e l L)) : derives G (Le e W).
Proof.
 eapply or_elim;[exact (discrete G Zero l (zero _ _))| |].
 - eapply left_equality;[|apply under;exact BT].
   eapply (ArithmeticNormalHistoryTraversal.finish _ W L l t e);[apply symmetry,here|
    apply under;exact (last _ _ _ _ _ _ _ _ HH)|apply under;exact (initial _ _ _ _ _ _ _ _ HH)].
 - eapply row_endpoint;[apply under;exact (initial _ _ _ _ _ _ _ _ HH)|].
   eapply ArithmeticNormalHistoryRows.use_rows;[apply under;exact (trace_rows _ _ _ _ _ _ _ _ HH)|apply here].
Defined.

Theorem histories G s W T M Q R m n c t e l L
 (MW:derives G (model W R m T)) (MM:derives G (model M R m Q))
 (BC:derives G (Le (capacity W n c) M)) (BT:derives G (Le t W)) (HH:derives G (history W T (depth s n) t e l L)) :
 derives G (prefix M Q n (wrap s c t) (wrap s c e) l).
Proof.
 pose (f:=fun k=>match k with 0=>W|1=>T|2=>M|3=>Q|4=>n|5=>c|6=>L|7=>l|_=>e end).
 assert (HR:derives G (ready s f R m)).
 { apply and_intro;[exact MW|]. apply and_intro;[exact MM|]. apply and_intro;[exact BC|].
   apply and_intro;[exact (length_bound _ _ _ _ _ _ _ _ HH)|]. apply and_intro;
     [exact (initial _ _ _ _ _ _ _ _ HH)|apply and_intro;[exact (endpoint _ _ _ _ _ _ _ _ BT HH)|exact (trace_rows _ _ _ _ _ _ _ _ HH)]]. }
 pose proof (all_elim _ _ l (all_times G s f R m HR)) as D;rewrite prop_inst in D.
 exact (use_at G s f l t D (reflexive G l) (last _ _ _ _ _ _ _ _ HH)).
Qed.

Definition component_bound G s c e : derives G (Le e (wrap s c e)).
Proof. apply ArithmeticCallBounds.forget_successor;destruct s;[apply first_bound|apply second_bound]. Defined.
Definition project_point G s W T M Q R m n c t H V e l L
 (MW:derives G (model W R m T)) (MM:derives G (model M R m Q)) (BC:derives G (Le (capacity W n c) M))
 (HP:derives G (profile M Q n (wrap s c t) H V)) (BT:derives G (Le t W)) (HL:derives G (Le l (Succ H)))
 (HH:derives G (history W T (depth s n) t e l L)) : derives G (And (Le l H) (Le e V)).
Proof.
 pose proof (histories G s W T M Q R m n c t e l L MW MM BC BT HH) as path.
 assert (BE:derives G (Le (wrap s c e) (storage M))).
 { apply ArithmeticNormalHistoryConstructors.length_storage.
   eapply transitive;[eapply (wrapped_bound G s W n c);exact (endpoint _ _ _ _ _ _ _ _ BT HH)|
     exact (ArithmeticHeadPathHistorySyntax.source_cover _ _ _ BC)]. }
 pose proof (ArithmeticLambdaWorkerProfile.observe_prefix G M Q n (wrap s c t) H V (wrap s c e) l HP BE HL path) as bounds.
 apply and_intro;[eapply and_left;exact bounds|eapply transitive;[apply component_bound|eapply and_right;exact bounds]].
Defined.

Theorem component_profile G s W T M Q R m n c t H V
 (MW:derives G (model W R m T)) (MM:derives G (model M R m Q))
 (BC:derives G (Le (capacity W n c) M))
 (HP:derives G (profile M Q n (wrap s c t) H V))
 (BH:derives G (Le (Succ H) W)) (BT:derives G (Le t W)) :
 derives G (profile W T (depth s n) t H V).
Proof.
 apply and_intro;[exact BH|]. apply and_intro;[exact BT|].
 pose proof (push 3 (storage W) G _ MW) as PW;unfold raise in PW;rewrite model_rename in PW.
 pose proof (push 3 (storage W) G _ MM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 (storage W) G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite capacity_rename in PC.
 pose proof (push 3 (storage W) G _ HP) as PP;unfold raise in PP;rewrite profile_rename,wrap_rename in PP.
 pose proof (push 3 (storage W) G _ BT) as PT;unfold raise in PT;cbn [rename_formula] in PT.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply project_point;[do 2 apply under;exact PW|do 2 apply under;exact PM|do 2 apply under;exact PC|
  do 2 apply under;exact PP|do 2 apply under;exact PT|apply under,here|].
 unfold up;rewrite <-depth_rename;apply here.
Qed.

Definition sentence s:=ArithmeticQuantifierBlocks.alls 11
 (let W:=Var 10 in let T:=Var 9 in let M:=Var 8 in let Q:=Var 7 in let R:=Var 6 in
  let m:=Var 5 in let n:=Var 4 in let c:=Var 3 in let t:=Var 2 in let H:=Var 1 in let V:=Var 0 in
  Imp (model W R m T) (Imp (model M R m Q) (Imp (Le (capacity W n c) M)
   (Imp (profile M Q n (wrap s c t) H V) (Imp (Le (Succ H) W)
     (Imp (Le t W) (profile W T (depth s n) t H V))))))).
Theorem universal s : derives [] (sentence s).
Proof.
 do 11 apply all_intro;do 6 apply imp_intro;eapply component_profile;
 [do 5 apply under|do 4 apply under|do 3 apply under|do 2 apply under|apply under|];apply here.
Qed.
End ArithmeticProductExposureProfile.
Print Assumptions ArithmeticProductExposureProfile.lift_edge.
Print Assumptions ArithmeticProductExposureProfile.histories.
Print Assumptions ArithmeticProductExposureProfile.component_profile.
Print Assumptions ArithmeticProductExposureProfile.universal.
