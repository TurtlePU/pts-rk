(** A bounded rank-induction row for actual normalized judgments. It is
    uniform in both contexts, the substitution and the two output fields.
    A row may be specialized to a newly constructed single environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCallSyntax
 ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticJointEnvironment
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax.
Module ArithmeticFusedWorkerRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition radius P N J:=Add (normal_bound P) (Add (normal_bound N) (Add (worker_bound N) J)).
Definition wf N n D:=fact (normal_table N) (Succ (normal_bound N)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D].
Definition room N B r n D E t A:=And (Le t B) (And (Le A B)
 (And (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;B]) (worker_bound N))
 (And (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;A;B]) (worker_bound N))
 (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;B;B]) (normal_bound N))))).
Lemma room_rename N B r n D E t A f : rename_formula f (room N B r n D E t A)=
 room (rename_parameters f N) (rename_term f B) (rename_term f r) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f A).
Proof. unfold room,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;cbn [rename_formula];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma room_subst N B r n D E t A f : subst_formula f (room N B r n D E t A)=
 room (subst_parameters f N) (subst_term f B) (subst_term f r) (subst_term f n)
 (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f A).
Proof. unfold room,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;cbn [subst_formula];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma room_bounded N B r n D E t A : bounded (room N B r n D E t A).
Proof. unfold room;do 4 (apply bounded_and;[constructor|]);constructor. Qed.
Definition data J t A L:=And (Le L J) (And (Le t J) (Le A J)).
Definition point P N J B r k C n D E t A L:=Imp (data J t A L) (Imp (room N B r n D E t A) (Imp (typing P k C t A)
 (Imp (ArithmeticHereditaryNormalSyntax.normal P k t) (Imp (wf N n D)
 (Imp (ArithmeticJointEnvironment.environment P N N L r k C n D E)
 (ArithmeticTypedReplacementSyntax.result P N B (worker_bound N) (worker_table N) r k C n D E t A)))))).
Definition row P N J B r:=alls 8 (radius P N J)
 (point (up_parameters 8 P) (up_parameters 8 N) (up 8 J) (up 8 B) (up 8 r)
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
Lemma point_bounded P N J B r k C n D E t A L : bounded (point P N J B r k C n D E t A L).
Proof. unfold point;apply bounded_imp;[unfold data;apply bounded_and;[constructor|apply bounded_and;constructor]|];apply bounded_imp;[apply room_bounded|];apply bounded_imp;[apply typing_bounded|apply bounded_imp;[apply ArithmeticHereditaryNormalSyntax.normal_bounded|]].
 apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply ArithmeticJointEnvironment.environment_bounded|
 apply ArithmeticTypedReplacementSyntax.result_bounded]]. Qed.
Lemma row_bounded P N J B r : bounded (row P N J B r).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P N J B r k C n D E t A L f : rename_formula f (point P N J B r k C n D E t A L)=
 point (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r)
 (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t)
 (rename_term f A) (rename_term f L).
Proof. unfold point,wf,data;cbn [rename_formula ];rewrite room_rename,typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 fact_rename,ArithmeticJointEnvironment.environment_rename,ArithmeticTypedReplacementSyntax.result_rename;reflexivity. Qed.
Lemma point_subst P N J B r k C n D E t A L f : subst_formula f (point P N J B r k C n D E t A L)=
 point (subst_parameters f P) (subst_parameters f N) (subst_term f J) (subst_term f B) (subst_term f r)
 (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t)
 (subst_term f A) (subst_term f L).
Proof. unfold point,wf,data;cbn [subst_formula ];rewrite room_subst,typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 fact_subst,ArithmeticJointEnvironment.environment_subst,ArithmeticTypedReplacementSyntax.result_subst;reflexivity. Qed.
Lemma row_rename P N J B r f : rename_formula f (row P N J B r)=
 row (rename_parameters f P) (rename_parameters f N) (rename_term f J) (rename_term f B) (rename_term f r).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_rename,!up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma row_subst P N J B r f : subst_formula f (row P N J B r)=
 row (subst_parameters f P) (subst_parameters f N) (subst_term f J) (subst_term f B) (subst_term f r).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!up_parameters_subst,!lifted_up;reflexivity. Qed.
Definition property P N J B:=row (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N)
 (shift_term J) (shift_term B) (Var 0).
Lemma property_inst P N J B r : inst r (property P N J B)=row P N J B r.
Proof. unfold property,inst;rewrite row_subst,!parameters_inst,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Definition predecessor G P N J B q
 (IH:derives G (ArithmeticInductionSyntax.before (property P N J B) (Succ q))) : derives G (row P N J B q).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ _ q IH (reflexive G (Succ q))) as H.
 rewrite property_inst in H;exact H. Defined.
Definition select G P N J B r k C n D E t A L
 (IH:derives G (row P N J B r)) (BD:derives G (data J t A L)) (HR:derives G (room N B r n D E t A))
 (HT:derives G (typing P k C t A)) (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k t))
 (WD:derives G (wf N n D)) (HE:derives G (ArithmeticJointEnvironment.environment P N N L r k C n D E)) :
 derives G (ArithmeticTypedReplacementSyntax.result P N B (worker_bound N) (worker_table N) r k C n D E t A).
Proof.
 pose proof (and_left _ _ _ BD) as BL.
 pose (a:=fun i=>nth i [k;C;n;D;E;t;A;L] Zero).
 assert (T:forall i,derives G (Le (nth i [k;C;t;A] Zero) (radius P N J))).
 { intro i;eapply transitive;[apply reflects;exact (field_bound G _ _
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] i HT)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (W:forall i,derives G (Le (nth i [n;D] Zero) (radius P N J))).
 { intro i;eapply transitive;[apply reflects;exact (field_bound G _ _
   (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D] i WD)|].
   unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
 assert (Z:derives G (Le E (radius P N J))).
 { eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
   [n;k;E] 2 (and_left _ _ _ HE))|].
   unfold radius;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. }
 assert (D0:derives G (Le L (radius P N J))).
 { eapply transitive;[exact BL|unfold radius;do 2 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left]. }
 assert (BA:forall i,i<8->derives G (Le (a i) (radius P N J))).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try lia;
   first [exact (T 0)|exact (T 1)|exact (W 0)|exact (W 1)|exact Z|exact (T 2)|exact (T 3)|exact D0]. }
 pose proof (assigned 8 G (radius P N J) _ a BA IH) as H.
 rewrite point_subst,!parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H BD) HR) HT) HN) WD) HE).
Defined.
End ArithmeticFusedWorkerRow.
Print Assumptions ArithmeticFusedWorkerRow.row_bounded.
Print Assumptions ArithmeticFusedWorkerRow.select.
