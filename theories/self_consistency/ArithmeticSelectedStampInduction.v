(** Bounded induction on a normal typing, retaining one stamp for its
    local rank evidence and all declared-variable and binder checks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampInduction ArithmeticSelectedStampWitness ArithmeticRankStampRequest ArithmeticRankStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSelectedStampInduction.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation input:=ArithmeticRankStampInduction.input.
Definition point X t (s:fs):=Imp (input (obs X) t s) (output X (s 0) (s 1) t (s 3)).
Definition row X t:=alls 10 (width (obs X)) (point (lift 10 X) (up 10 t) Var).
Definition property X:=row (ren S X) (Var 0).
Definition prior X t:=before (property X) t.
Lemma point_ren X t s f:rename_formula f (point X t s)=point (ren f X) (rename_term f t) (ArithmeticSuperdevelopmentSubstitutionInduction.ren f s).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticRankStampInduction.input_ren,output_ren;reflexivity. Qed.
Lemma point_sub X t s f:subst_formula f (point X t s)=point (sub f X) (subst_term f t) (ArithmeticSuperdevelopmentSubstitutionInduction.sub f s).
Proof. unfold point,input;cbn [subst_formula];rewrite normal_subst,typing_subst,request_subst,output_sub;reflexivity. Qed.
Lemma row_ren X t f:rename_formula f (row X t)=row (ren f X) (rename_term f t).
Proof. unfold row;rewrite all_block_rename,point_ren,ren_lift,up_rename;reflexivity. Qed.
Lemma row_sub X t f:subst_formula f (row X t)=row (sub f X) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift,lifted_up;reflexivity. Qed.
Lemma property_inst X t:inst t (property X)=row X t.
Proof. unfold inst,property;rewrite row_sub,sub_shift;reflexivity. Qed.
Lemma property_ren X f:rename_formula (lift_rename f) (property X)=property (ren f X).
Proof. unfold property;rewrite row_ren,ren_shift;reflexivity. Qed.
Lemma prior_ren X t f:rename_formula f (prior X t)=prior (ren f X) (rename_term f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G X t s (R:derives G (row X t)) (C:forall i,i<10->derives G (Le (s i) (width (obs X))))
 (I:derives G (input (obs X) t s)):derives G (output X (s 0) (s 1) t (s 3)).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 10 G (width (obs X)) _ s C R) as F.
 rewrite point_sub,assign_lift,assign_up in F;exact (imp_elim _ _ _ F I). Defined.
Definition child G X t u s (R:derives G (prior X t)) (LT:derives G (Le (Succ u) t))
 (C:forall i,i<10->derives G (Le (s i) (width (obs X)))) (I:derives G (input (obs X) u s)):derives G (output X (s 0) (s 1) u (s 3)).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ t u R LT) as F;rewrite property_inst in F;exact (use _ _ _ _ F C I). Defined.
Definition step G X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall t s,
 derives K (prior (ren f X) t)->(forall i,i<10->derives K (Le (s i) (width (obs (ren f X)))))->
 derives K (input (obs (ren f X)) t s)->derives K (output (ren f X) (s 0) (s 1) t (s 3)).
Theorem all_rows G X (go:step G X):derives G (All (property X)).
Proof.
 apply ArithmeticStrongInduction.course_of_values.
 - apply alls_bounded;unfold point,input;repeat first [apply output_bounded|apply request_bounded|apply normal_bounded|apply typing_bounded|constructor].
 - apply all_intro,imp_intro,introduce,imp_intro.
   set (f:=fun i:nat=>S (10+i)).
   match goal with |-derives ?K _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G K f) end.
   { intros A H;apply under;pose proof (renaming _ _ S H) as F.
     pose proof (push 10 (width (obs (ren S X))) _ _ (under _ (past (property X)) _ F)) as T.
     unfold raise in T;rewrite ArithmeticDomainSyntax.rename_formula_comp in T;exact T. }
   assert (qp:lift 10 (ren S X)=ren f X) by (unfold lift;rewrite ren_comp;reflexivity).
   specialize (go _ f m (up 10 (Var 0)) Var);rewrite <-qp in go;apply go.
   + apply under. change (derives (context 10 (width (obs (ren S X))) (past (property X)::map shift_formula G))
       (prior (ren (fun i=>10+i) (ren S X)) (rename_term (fun i=>10+i) (Var 0)))).
     rewrite <-prior_ren;apply (push 10 (width (obs (ren S X))));unfold prior;rewrite <-property_ren;apply here.
   + intros i H;apply under;exact (ArithmeticClauseAssignments.variable_bound 10 (width (obs (ren S X))) _ i H).
   + apply here.
Qed.
End ArithmeticSelectedStampInduction.
Print Assumptions ArithmeticSelectedStampInduction.all_rows.
