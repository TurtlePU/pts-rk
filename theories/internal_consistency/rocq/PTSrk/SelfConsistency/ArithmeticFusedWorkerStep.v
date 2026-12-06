(** Consume the lower rank row at the generated body. Both literal
    SubstituteForm heads, for the subject and the dependent classifier,
    follow from the one recursive call and the same Push. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticIdentityReplaceSetup
 ArithmeticTypingContext ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedSingleOperations ArithmeticFactTransport
 ArithmeticFusedIdentityLimit ArithmeticFusedDataEnvironment ArithmeticFusedBetaReset ArithmeticFusedWorkerRow ArithmeticJointEnvironment
 ArithmeticJointBetaInputs ArithmeticTypedRankDescent.
Module ArithmeticFusedWorkerStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition sub q n t U v:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;t;U;v].
Definition app q n Ann t U v:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [Succ q;n;binary TLam Ann t;U;v].
Definition guards N B q n Ann t C U:=And (Le (sub q n t U B) (worker_bound N))
 (And (Le (sub q n C U B) (worker_bound N)) (Le (app q n Ann t U B) (worker_bound N))).
Lemma guards_rename N B q n Ann t C U f : rename_formula f (guards N B q n Ann t C U)=
 guards (rename_parameters f N) (rename_term f B) (rename_term f q) (rename_term f n)
 (rename_term f Ann) (rename_term f t) (rename_term f C) (rename_term f U).
Proof. unfold guards,sub,app,ArithmeticHereditaryProgram.query;cbn [rename_formula];rewrite !ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition sub_monotone G q n t U v B (HB:derives G (Le v B)) : derives G (Le (sub q n t U v) (sub q n t U B)).
Proof. unfold sub,ArithmeticHereditaryProgram.query,invoke;do 6 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]);
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HB|apply reflexive]. Defined.
Definition app_monotone G q n Ann t U v B (HB:derives G (Le v B)) :
 derives G (Le (app q n Ann t U v) (app q n Ann t U B)).
Proof. unfold app,ArithmeticHereditaryProgram.query,invoke;do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]);
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HB|apply reflexive]. Defined.
Definition body_sub G N q n E t U v (MN:derives G (conditions N))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
 ArithmeticHereditaryProgram.Push [Zero;n;U;E])) (HR:derives G (replaced N q n E t v))
 (HC:derives G (Le (sub q n t U v) (worker_bound N))) :
 derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
 ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;t;U;v]).
Proof.
 eapply ArithmeticHereditaryConstructors.substitute;[exact (worker_model G N MN)|exact HP| |exact HC].
 eapply ArithmeticFactTransport.transport;[|exact HR].
 split;[apply eq_reflexivity|split;[apply symmetry,ArithmeticAdditionOrder.left_zero|]].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition value N q n D Ann t C U v V:=And (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
 ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;t;U;v])
 (And (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;C;U;V])
 (And (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply [Succ q;n;binary TLam Ann t;U;v])
 (And (typing N n D v V) (ArithmeticHereditaryNormalSyntax.normal N n v)))).
Definition completed N B q n D Ann t C U:=exists_block 2 B
 (value (up_parameters 2 N) (up 2 q) (up 2 n) (up 2 D) (up 2 Ann) (up 2 t) (up 2 C) (up 2 U) (Var 1) (Var 0)).
Lemma value_rename N q n D Ann t C U v V f : rename_formula f (value N q n D Ann t C U v V)=
 value (rename_parameters f N) (rename_term f q) (rename_term f n) (rename_term f D) (rename_term f Ann)
 (rename_term f t) (rename_term f C) (rename_term f U) (rename_term f v) (rename_term f V).
Proof. unfold value;cbn [rename_formula];rewrite !ArithmeticHereditaryFacts.fact_rename,typing_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma value_subst N q n D Ann t C U v V f : subst_formula f (value N q n D Ann t C U v V)=
 value (subst_parameters f N) (subst_term f q) (subst_term f n) (subst_term f D) (subst_term f Ann)
 (subst_term f t) (subst_term f C) (subst_term f U) (subst_term f v) (subst_term f V).
Proof. unfold value,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite !fact_subst,typing_subst,
 ArithmeticHereditaryNormalSyntax.normal_subst;cbn [map subst_term];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma completed_rename N B q n D Ann t C U f : rename_formula f (completed N B q n D Ann t C U)=
 completed (rename_parameters f N) (rename_term f B) (rename_term f q) (rename_term f n) (rename_term f D)
 (rename_term f Ann) (rename_term f t) (rename_term f C) (rename_term f U).
Proof. unfold completed;rewrite ArithmeticBoundedClauseSyntax.block_rename,value_rename,!up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma completed_bounded N B q n D Ann t C U : bounded (completed N B q n D Ann t C U).
Proof. apply exists_bounded;unfold value;do 3 (apply bounded_and;[apply fact_bounded|]).
 apply bounded_and;[apply typing_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded]. Qed.
Definition from_outputs G P N B q n D Ann t A C E U v V
 (MN:derives G (conditions N)) (HG:derives G (guards N B q n Ann t C U))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E]))
 (BV:derives G (Le v B)) (BT:derives G (Le V B))
 (HW:derives G (ArithmeticTypedReplacementSyntax.point P N (worker_bound N) (worker_table N) q (Succ n)
 (binary GExtend D A) n D E t C v V)) : derives G (completed N B q n D Ann t C U).
Proof.
 pose proof (body_sub G N q n E t U v MN HP (and_left _ _ _ HW)
  (transitive _ _ _ _ (sub_monotone G q n t U v B BV) (and_left _ _ _ HG))) as RT.
 pose proof (body_sub G N q n E C U V MN HP (and_left _ _ _ (and_right _ _ _ HW))
  (transitive _ _ _ _ (sub_monotone G q n C U V B BT) (and_left _ _ _ (and_right _ _ _ HG)))) as RC.
 unfold completed;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>v end));
 [intros [|[|i]] Hi;try lia;assumption|].
 rewrite value_subst,parameters_assign,!assign_up;cbn [subst_term].
 apply and_intro;[exact RT|apply and_intro;[exact RC|apply and_intro]].
 - eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model G N MN)|exact RT|].
   eapply transitive;[exact (app_monotone G q n Ann t U v B BV)|do 2 eapply and_right;exact HG].
 - apply and_intro;[eapply and_left;do 2 eapply and_right;exact HW|eapply and_left;do 3 eapply and_right;exact HW].
Defined.
Definition reset_room N B q n D t C U:=ArithmeticFusedWorkerRow.room N B q n D
 (binary GExtend (ArithmeticFusedIdentityLimit.bound n) U) t C.
Lemma reset_room_rename N B q n D t C U f : rename_formula f (reset_room N B q n D t C U)=
 reset_room (rename_parameters f N) (rename_term f B) (rename_term f q) (rename_term f n) (rename_term f D)
 (rename_term f t) (rename_term f C) (rename_term f U).
Proof. unfold reset_room;rewrite ArithmeticFusedWorkerRow.room_rename,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticFusedIdentityLimit.bound_rename;reflexivity. Qed.
Definition concrete_room G N B q n D t C U E (HC:derives G (reset_room N B q n D t C U))
 (BE:derives G (Le E (ArithmeticFusedIdentityLimit.bound n))) :
 derives G (ArithmeticFusedWorkerRow.room N B q n D (binary GExtend E U) t C).
Proof.
 assert (Z:derives G (Le (binary GExtend E U) (binary GExtend (ArithmeticFusedIdentityLimit.bound n) U))).
 { unfold binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact BE|apply reflexive]]. }
 assert (Q:forall a,derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [q;n;binary GExtend E U;a;B])
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [q;n;binary GExtend (ArithmeticFusedIdentityLimit.bound n) U;a;B]))).
 { intro a;unfold ArithmeticHereditaryProgram.query,invoke;do 3 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]);
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact Z|apply reflexive]. }
 apply and_intro;[eapply and_left;exact HC|apply and_intro;[eapply and_left;eapply and_right;exact HC|]].
 apply and_intro;[eapply transitive;[apply Q|eapply and_left;do 2 eapply and_right;exact HC]|].
 apply and_intro;[eapply transitive;[apply Q|eapply and_left;do 3 eapply and_right;exact HC]|do 4 eapply and_right;exact HC].
Defined.
Definition with_environment G P N J B q n D Ann t A C E U L
 (IH:derives G (ArithmeticFusedWorkerRow.row P N J B q)) (MN:derives G (conditions N))
 (HG:derives G (guards N B q n Ann t C U)) (BL:derives G (ArithmeticFusedWorkerRow.data J t C L))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B q n D E t C))
 (HT:derives G (typing P (Succ n) (binary GExtend D A) t C))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P (Succ n) t))
 (WD:derives G (ArithmeticFusedWorkerRow.wf N n D))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E]))
 (HE:derives G (ArithmeticJointEnvironment.environment P N N L q (Succ n) (binary GExtend D A) n D E)) :
 derives G (completed N B q n D Ann t C U).
Proof.
 pose proof (push 2 B G _ MN) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ HG) as PG;unfold raise in PG;rewrite guards_rename in PG.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact (ArithmeticFusedWorkerRow.select G P N J B q _ _ _ _ _ _ _ L IH BL HR HT HN WD HE)].
 unfold raise;rewrite completed_rename.
 eapply (from_outputs _ (up_parameters 2 P) (up_parameters 2 N) _ _ _ _ _ _ (up 2 A) _ (up 2 E) _ (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PG|apply under;exact PP|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(lia))|apply here].
Defined.

Definition consume G H J B q n D Ann t A C U av bv
 (IH:derives G (ArithmeticInductionSyntax.before (ArithmeticFusedWorkerRow.property
 (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) J B) (Succ q)))
 (HM:derives G (ArithmeticTypedSingleSetup.conditions H))
 (HG:derives G (guards (ArithmeticTypedSingleSetup.target H) B q n Ann t C U))
 (HR:derives G (reset_room (ArithmeticTypedSingleSetup.target H) B q n D t C U))
 (BL:derives G (Le (ArithmeticFusedDataEnvironment.limit n D A U) J))
 (BF:derives G (And (Le t J) (Le C J)))
 (TU:derives G (typing (ArithmeticTypedSingleSetup.source H) n D U A))
 (HL:derives G (ArithmeticFusedBetaReset.lower H q n D Ann t A C U av bv)) :
 derives G (completed (ArithmeticTypedSingleSetup.target H) B q n D Ann t C U).
Proof.
 pose proof (ArithmeticFusedWorkerRow.predecessor G _ _ J B q IH) as IR.
 pose proof (ArithmeticTypedLiftSetup.new_target_model G (ArithmeticTypedSingleSetup.lift_setup H)
  (ArithmeticTypedSingleSetup.models G H HM)) as MN.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D U A
  (normal_model G (ArithmeticTypedSingleSetup.target H) MN) (ArithmeticTypedSingleOperations.target_typing G H n D U A HM TU)) as WD.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL))) as K.
 pose proof (and_left _ _ _ K) as HT. pose proof (and_left _ _ _ (and_right _ _ _ K)) as HN.
 pose proof (renaming _ _ Datatypes.S IR) as PI;rewrite ArithmeticFusedWorkerRow.row_rename in PI.
 pose proof (renaming _ _ Datatypes.S MN) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite guards_rename in PG.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite reset_room_rename in PR.
 pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF.
 pose proof (renaming _ _ Datatypes.S BL) as PB;cbn [rename_formula] in PB;rewrite ArithmeticFusedDataEnvironment.limit_rename in PB.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN;cbn [rename_term] in PN.
 pose proof (renaming _ _ Datatypes.S WD) as PW;rewrite ArithmeticNormalizedFacts.fact_rename in PW;cbn [map rename_term] in PW.
 eapply ex_elim;[exact (and_right _ _ _ (and_right _ _ _ K))|].
 unfold shift_formula;rewrite completed_rename.
 eapply (with_environment _ (rename_parameters Datatypes.S (ArithmeticTypedSingleSetup.new_source H)) _
    (shift_term J) _ _ _ _ _ _ (shift_term A) _ (binary GExtend (Var 0) (shift_term U)) _ _);
 [apply under;exact PI|apply under;exact PM|apply under;exact PG|apply and_intro;[apply under;exact PB|apply under;exact PF]|eapply concrete_room;[apply under;exact PR|eapply and_left;eapply and_right;apply here]|apply under;exact PT|
  apply under;exact PN|apply under;exact PW|eapply and_left;do 2 eapply and_right;apply here|
  do 3 eapply and_right;apply here].
Defined.

(** Once this branch returns, install its actual result into the parent's
    original application worker with the parent's two structural subcalls. *)
Definition install G N B q n D Ann body A U v V E t u
 (MN:derives G (conditions N)) (BV:derives G (Le v B))
 (HC:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [Succ q;n;E;binary TApp t u;B]) (worker_bound N)))
 (RF:derives G (replaced N (Succ q) n E t (binary TLam Ann body)))
 (RU:derives G (replaced N (Succ q) n E u U))
 (HV:derives G (value N q n D Ann body A U v V)) :
 derives G (replaced N (Succ q) n E (binary TApp t u) v).
Proof.
 eapply ArithmeticHereditaryConstructors.replace_application;
 [exact (worker_model G N MN)|exact RF|exact RU|eapply and_left;do 2 eapply and_right;exact HV|].
 eapply transitive;[|exact HC].
 unfold ArithmeticHereditaryProgram.query,invoke;do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]);
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BV|apply reflexive].
Defined.

Definition beta G P H J M q k C f u U A B Ann body Anew Bnew n D a av b bv
 (MP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (HM:derives G (ArithmeticTypedSingleSetup.conditions H))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (ArithmeticTypedEnvironmentSyntax.typing P k C A (unary TSort a)))
 (TB:derives G (ArithmeticTypedEnvironmentSyntax.typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table P) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table P) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) Natural [b;bv]))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P (Succ q) k C f (binary TPi A B) (binary TLam Ann body)))
 (TF:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) n D (binary TLam Ann body) (binary TPi Anew Bnew)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticTypedSingleSetup.source H) n (binary TLam Ann body)))
 (TD:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) n D Anew (unary TSort a)))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) n D U Anew))
 (NU:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticTypedSingleSetup.source H) n U))
 (ND:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (ArithmeticTypedSingleSetup.source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (ArithmeticTypedSingleSetup.source H))) Natural [a;av]))
 (BW:derives G (Le q (ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H))))
 (IH:derives G (ArithmeticInductionSyntax.before (ArithmeticFusedWorkerRow.property
 (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) J M) (Succ q)))
 (HG:derives G (guards (ArithmeticTypedSingleSetup.target H) M q n Ann body Bnew U))
 (HR:derives G (reset_room (ArithmeticTypedSingleSetup.target H) M q n D body Bnew U))
 (BL:derives G (Le (ArithmeticFusedDataEnvironment.limit n D Anew U) J))
 (BF:derives G (And (Le body J) (Le Bnew J))) :
 derives G (completed (ArithmeticTypedSingleSetup.target H) M q n D Ann body Bnew U).
Proof.
 eapply (consume G H J M q n D Ann body Anew Bnew U av bv);
 [exact IH|exact HM|exact HG|exact HR|exact BL|exact BF|exact TU|].
 exact (ArithmeticFusedBetaReset.beta G P H q k C f u U A B Ann body Anew Bnew n D a av b bv
 MP HM HN HA TA TB NA NB HH TF NF TD TU NU ND BW).
Defined.

Definition zero G P k C f u A B Ann body a av b bv
 (MP:derives G (conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P Zero k C f (binary TPi A B) (binary TLam Ann body))) :
 derives G Bot.
Proof. apply (ArithmeticTypedRankDescent.rank_zero_impossible G av bv).
 exact (ArithmeticJointBetaInputs.source_bounds G P Zero k C f u A B Ann body a av b bv MP HN HA TA TB NA NB HH). Defined.
End ArithmeticFusedWorkerStep.
Print Assumptions ArithmeticFusedWorkerStep.zero.
Print Assumptions ArithmeticFusedWorkerStep.beta.
Print Assumptions ArithmeticFusedWorkerStep.install.
