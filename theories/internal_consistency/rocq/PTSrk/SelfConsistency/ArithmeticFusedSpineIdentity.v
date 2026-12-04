(** At a successor depth construct the genuine extended identity and retain
    its literal parent; no input identity or substitution is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityEnvironmentViews ArithmeticElementaryIdentityExport
 ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticFactTransport ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments.
Module ArithmeticFusedSpineIdentity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation id:=ArithmeticIdentityReplaceSyntax.identity.
Definition point I k J:=id I (Succ k) (Ext J fresh).
Definition result I k:=BEx (syntax_bound I) (point (rename_parameters Datatypes.S I) (shift_term k) (Var 0)).
Lemma point_ren I k J g:rename_formula g (point I k J)=point (rename_parameters g I) (rename_term g k) (rename_term g J).
Proof. unfold point;rewrite ArithmeticIdentityReplaceSyntax.identity_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_sub I k J g:subst_formula g (point I k J)=point (subst_parameters g I) (subst_term g k) (subst_term g J).
Proof. unfold point,id;rewrite ArithmeticCheckerFacts.fact_subst;cbn [map subst_term];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma result_ren I k g:rename_formula g (result I k)=result (rename_parameters g I) (rename_term g k).
Proof. unfold result,BEx;cbn [rename_formula rename_term lift_rename];rewrite point_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Definition pack G I k J (B:derives G (Le J (syntax_bound I))) (H:derives G (point I k J)):derives G (result I k).
Proof. eapply (ex_intro _ _ J);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite instantiate_shift_term,point_sub,parameters_inst,instantiate_shift_term;apply and_intro;assumption. Defined.
Definition rebuild G I k E (M:derives G (conditions I)) (H:derives G (id I (Succ k) E)):derives G (result I k).
Proof.
 pose (B:=syntax_bound I). pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite ArithmeticIdentityReplaceSyntax.identity_rename in PH.
 eapply (eliminate 2 B);[|exact (ArithmeticIdentityEnvironmentViews.successor_view G B (syntax_table I) (Succ B) (source_table I) k E (source_model _ _ M) H)].
 unfold raise;rewrite result_ren.
 eapply (pack _ (up_parameters 2 I) (up 2 k) (Var 0));[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(auto))|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PH];split;[apply eq_reflexivity|split;[eapply and_left;apply here|exact tt]].
Defined.
Definition fresh_identity G I k (M:derives G (conditions I)) (B:derives G (Le (Succ k) (normal_bound I))):derives G (result I k).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G (normal_bound I) (syntax_bound I) (syntax_bound I) (syntax_table I) (source_table I)
 (Succ k) (original_model _ _ M) (source_model _ _ M) (identity_capacity _ _ M) (identity_capacity _ _ M) B)|].
 unfold shift_formula;rewrite result_ren. eapply (rebuild _ (rename_parameters Datatypes.S I) (shift_term k) (Var 0));[apply under;exact PM|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticFusedSpineIdentity.
Print Assumptions ArithmeticFusedSpineIdentity.fresh_identity.
