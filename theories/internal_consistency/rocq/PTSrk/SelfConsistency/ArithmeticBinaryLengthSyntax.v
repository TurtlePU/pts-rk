(** Bounded induction on the serialized tree for the two numerical lower
    bounds required by the doubled tower cut. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticBinaryLengthSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition bounds p l:=And (Le (numeral 6) l) (Le (Exp l) p).
Definition point B R t p l:=Imp (fact R (Succ B) Binary [t;p;l]) (bounds p l).
Definition at_code B R t:=alls 2 B (point (up 2 B) (up 2 R) (up 2 t) (Var 1) (Var 0)).
Definition property B R:=at_code (shift_term B) (shift_term R) (Var 0).
Lemma bounded_property B R : bounded (property B R).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|repeat constructor]. Qed.
Lemma point_rename B R t p l f : rename_formula f (point B R t p l)=
 point (rename_term f B) (rename_term f R) (rename_term f t) (rename_term f p) (rename_term f l).
Proof. unfold point,bounds;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma point_subst B R t p l s : subst_formula s (point B R t p l)=
 point (subst_term s B) (subst_term s R) (subst_term s t) (subst_term s p) (subst_term s l).
Proof. unfold point,bounds;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma at_rename B R t f : rename_formula f (at_code B R t)=at_code (rename_term f B) (rename_term f R) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst B R t s : subst_formula s (at_code B R t)=at_code (subst_term s B) (subst_term s R) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma instantiate B R t : inst t (property B R)=at_code B R t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R f : rename_formula (lift_rename f) (property B R)=property (rename_term f B) (rename_term f R).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R : past (property B R)=before (property (shift_term B) (shift_term R)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R t p l (H:derives G (at_code B R t)) (F:derives G (fact R (Succ B) Binary [t;p;l])) :
 derives G (bounds p l).
Proof.
 pose (f:=fun j=>match j with 0=>l|_=>p end).
 assert (Hsize:forall j,j<2->derives G (Le (f j) B)).
 { intros [|[|j]] Hj;try lia;unfold f;apply reflects;
   [exact (field_bound G R (Succ B) Binary [t;p;l] 2 F)|exact (field_bound G R (Succ B) Binary [t;p;l] 1 F)]. }
 pose proof (assigned 2 G B _ f Hsize H) as Q;rewrite point_subst,!assign_up in Q;exact (imp_elim _ _ _ Q F).
Defined.
End ArithmeticBinaryLengthSyntax.
