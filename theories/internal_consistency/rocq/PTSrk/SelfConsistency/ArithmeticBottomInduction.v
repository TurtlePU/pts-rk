(** The induction variable is the actual subject code. Only the payload of
    the forbidden product type is quantified, with a bound from the typing
    fact itself. Both the empty and the one-sort context use this induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticBottomContexts.
Module ArithmeticBottomInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticBottomContexts.ArithmeticBottomContexts.

Definition point mode tag V T k t x:=Imp (fact T (Succ V) AtomicNormal [k;t])
 (Not (fact T (Succ V) Typing [k;local_context mode;t;unary tag x])).
Definition at_subject mode V T k t:=alls 1 V
 (point mode TPi (up 1 V) (up 1 T) (up 1 k) (up 1 t) (Var 0)).
Definition property mode V T k:=at_subject mode (shift_term V) (shift_term T) (shift_term k) (Var 0).

Lemma bounded_property mode V T k : bounded (property mode V T k).
Proof. apply alls_bounded;unfold point,Not;apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|].
 apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma point_rename mode tag V T k t x f : rename_formula f (point mode tag V T k t x)=
 point mode tag (rename_term f V) (rename_term f T) (rename_term f k) (rename_term f t) (rename_term f x).
Proof. destruct mode;unfold point,Not;cbn [rename_formula];rewrite !fact_rename;cbn [map];rewrite unary_rename;reflexivity. Qed.
Lemma point_subst mode tag V T k t x f : subst_formula f (point mode tag V T k t x)=
 point mode tag (subst_term f V) (subst_term f T) (subst_term f k) (subst_term f t) (subst_term f x).
Proof. destruct mode;unfold point,Not,ArithmeticNormalizedFacts.fact,ArithmeticNormalizedProgram.query;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;cbn [map];rewrite ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma at_rename mode V T k t f : rename_formula f (at_subject mode V T k t)=
 at_subject mode (rename_term f V) (rename_term f T) (rename_term f k) (rename_term f t).
Proof. unfold at_subject;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst mode V T k t f : subst_formula f (at_subject mode V T k t)=
 at_subject mode (subst_term f V) (subst_term f T) (subst_term f k) (subst_term f t).
Proof. unfold at_subject;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma instantiate mode V T k t : inst t (property mode V T k)=at_subject mode V T k t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename mode V T k f : rename_formula (lift_rename f) (property mode V T k)=
 property mode (rename_term f V) (rename_term f T) (rename_term f k).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property mode V T k : past (property mode V T k)=
 before (property mode (shift_term V) (shift_term T) (shift_term k)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.

Definition use_at G mode V T k t x
 (H:derives G (at_subject mode V T k t))
 (HN:derives G (fact T (Succ V) AtomicNormal [k;t]))
 (HT:derives G (fact T (Succ V) Typing [k;local_context mode;t;unary TPi x])) : derives G Bot.
Proof.
 assert (HX:derives G (Le x V)).
 { eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ V) (slot Typing)
     [k;local_context mode;t;unary TPi x] 3 HT). }
 pose proof (assigned 1 G V _ (fun _=>x) (fun _ _=>HX) H) as HP.
 rewrite point_subst,!assign_up in HP.
 exact (imp_elim _ _ _ (imp_elim _ _ _ HP HN) HT).
Defined.
End ArithmeticBottomInduction.
Print Assumptions ArithmeticBottomInduction.use_at.
