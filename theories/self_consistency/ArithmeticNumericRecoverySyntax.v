(** Recover a positive numeral whenever its literal head fits the target
    model. The source model may be arbitrarily larger. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallBounds ArithmeticCallSyntax.
Module ArithmeticNumericRecoverySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition point B R W T a n:=Imp (fact R (Succ B) Positive [a;n])
 (Imp (Le (invoke Positive [a;n]) W) (fact T (Succ W) Positive [a;n])).
Definition at_code B R W T a:=alls 1 B
 (point (up 1 B) (up 1 R) (up 1 W) (up 1 T) (up 1 a) (Var 0)).
Definition property B R W T:=at_code (shift_term B) (shift_term R) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded B R W T a n : bounded (point B R W T a n).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma at_bounded B R W T a : bounded (at_code B R W T a).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R W T a n f : rename_formula f (point B R W T a n)=
 point (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f a) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst B R W T a n s : subst_formula s (point B R W T a n)=
 point (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s a) (subst_term s n).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename B R W T a f : rename_formula f (at_code B R W T a)=
 at_code (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f a).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B R W T a s : subst_formula s (at_code B R W T a)=
 at_code (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s a).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R W T a : inst a (property B R W T)=at_code B R W T a.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R W T f : rename_formula (lift_rename f) (property B R W T)=
 property (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R W T : past (property B R W T)=
 before (property (shift_term B) (shift_term R) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R W T a n (HP:derives G (at_code B R W T a))
 (HF:derives G (fact R (Succ B) Positive [a;n])) (HC:derives G (Le (invoke Positive [a;n]) W)) :
 derives G (fact T (Succ W) Positive [a;n]).
Proof.
 assert (HB:forall i,i<1->derives G (Le n B)) by
 (intros;apply reflects;exact (field_bound G R (Succ B) Positive [a;n] 1 HF)).
 pose proof (assigned 1 G B _ (fun _=>n) HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HC).
Defined.
Definition prior G B R W T a x n (HP:derives G (before (property B R W T) a))
 (HX:derives G (Le (Succ x) a)) (HF:derives G (fact R (Succ B) Positive [x;n]))
 (HC:derives G (Le (invoke Positive [x;n]) W)) : derives G (fact T (Succ W) Positive [x;n]).
Proof. pose proof (use_row G _ a x HP HX) as H;rewrite property_inst in H;exact (use_at G B R W T x n H HF HC). Defined.
End ArithmeticNumericRecoverySyntax.
Print Assumptions ArithmeticNumericRecoverySyntax.use_at.
