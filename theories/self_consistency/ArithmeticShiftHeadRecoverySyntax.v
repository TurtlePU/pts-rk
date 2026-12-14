(** Recover original Shift while retaining one ceiling for all literal heads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticFactTransport.
Module ArithmeticShiftHeadRecoverySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticFactTransport.ArithmeticFactTransport.
Definition point B R W T D t k u:=Imp (fact R (Succ B) Shift [k;t;u])
 (Imp (Le (invoke Shift [k;t;u]) D) (fact T (Succ W) Shift [k;t;u])).
Definition at_code B R W T D t:=alls 2 B
 (point (up 2 B) (up 2 R) (up 2 W) (up 2 T) (up 2 D) (up 2 t) (Var 1) (Var 0)).
Definition property B R W T D:=at_code (shift_term B) (shift_term R) (shift_term W) (shift_term T) (shift_term D) (Var 0).
Lemma point_bounded B R W T D t k u : bounded (point B R W T D t k u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma at_bounded B R W T D t : bounded (at_code B R W T D t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R W T D t k u f : rename_formula f (point B R W T D t k u)=
 point (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f t) (rename_term f k) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,invoke_rename;reflexivity. Qed.
Lemma point_subst B R W T D t k u s : subst_formula s (point B R W T D t k u)=
 point (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s D) (subst_term s t) (subst_term s k) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,invoke_subst;reflexivity. Qed.
Lemma at_rename B R W T D t f : rename_formula f (at_code B R W T D t)=
 at_code (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst B R W T D t s : subst_formula s (at_code B R W T D t)=
 at_code (subst_term s B) (subst_term s R) (subst_term s W) (subst_term s T) (subst_term s D) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R W T D t : inst t (property B R W T D)=at_code B R W T D t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R W T D f : rename_formula (lift_rename f) (property B R W T D)=
 property (rename_term f B) (rename_term f R) (rename_term f W) (rename_term f T) (rename_term f D).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R W T D : past (property B R W T D)=
 before (property (shift_term B) (shift_term R) (shift_term W) (shift_term T) (shift_term D)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R W T D t k u (HP:derives G (at_code B R W T D t))
 (HF:derives G (fact R (Succ B) Shift [k;t;u])) (HC:derives G (Le (invoke Shift [k;t;u]) D)) :
 derives G (fact T (Succ W) Shift [k;t;u]).
Proof.
 pose (s:=fun i=>match i with 0=>u|_=>k end).
 assert (HB:forall i,i<2->derives G (Le (s i) B)).
 { intros [|[|i]] Hi;try lia;unfold s;apply reflects;
 [exact (field_bound G R (Succ B) Shift [k;t;u] 2 HF)|exact (field_bound G R (Succ B) Shift [k;t;u] 0 HF)]. }
 pose proof (assigned 2 G B _ s HB HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HC).
Defined.
Definition prior G B R W T D t a k u (HP:derives G (before (property B R W T D) t))
 (HA:derives G (Le (Succ a) t)) (HF:derives G (fact R (Succ B) Shift [k;a;u]))
 (HC:derives G (Le (invoke Shift [k;a;u]) D)) : derives G (fact T (Succ W) Shift [k;a;u]).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact (use_at G B R W T D a k u H HF HC). Defined.
Definition query_equal G k t u p a v D (HK:derives G (Eq k p)) (HT:derives G (Eq t a))
 (HU:derives G (Eq u v)) (HB:derives G (Le (invoke Shift [k;t;u]) D)) : derives G (Le (invoke Shift [p;a;v]) D).
Proof. eapply left_equality;[exact (ArithmeticFactTransport.call_equal G Shift [k;t;u] [p;a;v] (HK,(HT,(HU,tt))))|exact HB]. Defined.
End ArithmeticShiftHeadRecoverySyntax.
Print Assumptions ArithmeticShiftHeadRecoverySyntax.use_at.
