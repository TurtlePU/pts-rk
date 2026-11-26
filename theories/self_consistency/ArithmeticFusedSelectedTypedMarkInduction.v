(** Bounded induction on a normal typing, with a single mark carrying both
    the selected-stamp payload and all recursively typed descendant rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampInduction ArithmeticSelectedStampWitness ArithmeticRankStampRequest ArithmeticRankStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticFusedSelectedTypedMarkWitness.
Module ArithmeticFusedSelectedTypedMarkInduction.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkWitness.ArithmeticFusedSelectedTypedMarkWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation input:=ArithmeticRankStampInduction.input.
Definition point X Z t (s:fs):=Imp (input (obs X) t s) (output X Z (s 0) (s 1) t (s 2) (s 3)).
Definition row X Z t:=alls 10 (width (obs X)) (point (lift 10 X) (up 10 Z) (up 10 t) Var).
Definition property X Z:=row (ren S X) (shift_term Z) (Var 0).
Definition prior X Z t:=before (property X Z) t.
Lemma point_ren X Z t s f:rename_formula f (point X Z t s)=point (ren f X) (rename_term f Z) (rename_term f t) (ArithmeticSuperdevelopmentSubstitutionInduction.ren f s).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticRankStampInduction.input_ren,output_ren;reflexivity. Qed.
Lemma point_sub X Z t s f:subst_formula f (point X Z t s)=point (sub f X) (subst_term f Z) (subst_term f t) (ArithmeticSuperdevelopmentSubstitutionInduction.sub f s).
Proof. unfold point,input;cbn [subst_formula];rewrite normal_subst,typing_subst,request_subst,output_sub;reflexivity. Qed.
Lemma row_ren X Z t f:rename_formula f (row X Z t)=row (ren f X) (rename_term f Z) (rename_term f t).
Proof. unfold row;rewrite all_block_rename,point_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma row_sub X Z t f:subst_formula f (row X Z t)=row (sub f X) (subst_term f Z) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift,!lifted_up;reflexivity. Qed.
Lemma property_inst X Z t:inst t (property X Z)=row X Z t.
Proof. unfold inst,property;rewrite row_sub,sub_shift,instantiate_shift_term;reflexivity. Qed.
Lemma property_ren X Z f:rename_formula (lift_rename f) (property X Z)=property (ren f X) (rename_term f Z).
Proof. unfold property;rewrite row_ren,ren_shift,rename_shift;reflexivity. Qed.
Lemma prior_ren X Z t f:rename_formula f (prior X Z t)=prior (ren f X) (rename_term f Z) (rename_term f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G X Z t s (R:derives G (row X Z t)) (C:forall i,i<10->derives G (Le (s i) (width (obs X))))
 (I:derives G (input (obs X) t s)):derives G (output X Z (s 0) (s 1) t (s 2) (s 3)).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 10 G (width (obs X)) _ s C R) as F.
 rewrite point_sub,assign_lift,!assign_up in F;exact (imp_elim _ _ _ F I). Defined.
Definition child G X Z t u s (R:derives G (prior X Z t)) (LT:derives G (Le (Succ u) t))
 (C:forall i,i<10->derives G (Le (s i) (width (obs X)))) (I:derives G (input (obs X) u s)):derives G (output X Z (s 0) (s 1) u (s 2) (s 3)).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ t u R LT) as F;rewrite property_inst in F;exact (use _ _ _ _ _ F C I). Defined.
Definition step G X Z:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall t s,
 derives K (prior (ren f X) (rename_term f Z) t)->(forall i,i<10->derives K (Le (s i) (width (obs (ren f X)))))->
 derives K (input (obs (ren f X)) t s)->derives K (output (ren f X) (rename_term f Z) (s 0) (s 1) t (s 2) (s 3)).
Theorem all_rows G X Z (go:step G X Z):derives G (All (property X Z)).
Proof.
 apply ArithmeticStrongInduction.course_of_values.
 - apply alls_bounded;unfold point,input;repeat first [apply bounded_output|apply request_bounded|apply normal_bounded|apply typing_bounded|constructor].
 - apply all_intro,imp_intro,introduce,imp_intro.
   set (f:=fun i:nat=>S (10+i)).
   match goal with |-derives ?K _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G K f) end.
   { intros A H;apply under;pose proof (renaming _ _ S H) as F.
     pose proof (push 10 (width (obs (ren S X))) _ _ (under _ (past (property X Z)) _ F)) as T.
     unfold raise in T;rewrite ArithmeticDomainSyntax.rename_formula_comp in T;exact T. }
   assert (qp:lift 10 (ren S X)=ren f X) by (unfold lift;rewrite ren_comp;reflexivity).
   specialize (go _ f m (up 10 (Var 0)) Var);rewrite <-qp in go;replace (rename_term f Z) with (up 10 (shift_term Z)) in go by (unfold f,up,shift_term;rewrite rename_term_comp;reflexivity);apply go.
   + apply under. change (derives (context 10 (width (obs (ren S X))) (past (property X Z)::map shift_formula G))
       (prior (ren (fun i=>10+i) (ren S X)) (rename_term (fun i=>10+i) (shift_term Z)) (rename_term (fun i=>10+i) (Var 0)))).
     rewrite <-prior_ren;apply (push 10 (width (obs (ren S X))));unfold prior;rewrite <-property_ren;apply here.
   + intros i H;apply under;exact (ArithmeticClauseAssignments.variable_bound 10 (width (obs (ren S X))) _ i H).
   + apply here.
Qed.
End ArithmeticFusedSelectedTypedMarkInduction.
Print Assumptions ArithmeticFusedSelectedTypedMarkInduction.all_rows.
