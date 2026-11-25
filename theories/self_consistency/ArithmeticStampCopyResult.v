(** The same existential witnesses certify the old rank conclusion and the
    actual copying operation on numerical decorations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedSubstitutionResult ArithmeticStampCopyProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition copied (p:fs) k t b l:=ArithmeticStampCopyProgram.copied (p 38) (p 37) (p 11) k t b l.
Definition payload (p:fs) k t b m u g old l h:=And (ArithmeticRankedSubstitutionResult.payload p m u g old l h) (copied p k t b l).
Definition output (p:fs) k t b m u g old:=exists_block 2 (p 4) (payload (ren (fun i=>2+i) p) (up 2 k) (up 2 t) (up 2 b) (up 2 m) (up 2 u) (up 2 g) (up 2 old) (Var 1) (Var 0)).
Lemma payload_rename p k t b m u g old l h f:rename_formula f (payload p k t b m u g old l h)=payload (ren f p) (rn f k) (rn f t) (rn f b) (rn f m) (rn f u) (rn f g) (rn f old) (rn f l) (rn f h).
Proof. unfold payload,copied;cbn [rename_formula];rewrite ArithmeticRankedSubstitutionResult.payload_rename,ArithmeticStampCopyProgram.copied_rename;reflexivity. Qed.
Lemma payload_subst p k t b m u g old l h f:subst_formula f (payload p k t b m u g old l h)=payload (sub f p) (st f k) (st f t) (st f b) (st f m) (st f u) (st f g) (st f old) (st f l) (st f h).
Proof. unfold payload,copied;cbn [subst_formula];rewrite ArithmeticRankedSubstitutionResult.payload_subst,ArithmeticStampCopyProgram.copied_subst;reflexivity. Qed.
Lemma payload_ext p q k t b m u g old l h (E:forall j,p j=q j):payload p k t b m u g old l h=payload q k t b m u g old l h.
Proof. unfold payload,copied;rewrite (ArithmeticRankedSubstitutionResult.payload_ext _ q _ _ _ _ _ _ E);repeat rewrite E;reflexivity. Qed.
Lemma output_rename p k t b m u g old f:rename_formula f (output p k t b m u g old)=output (ren f p) (rn f k) (rn f t) (rn f b) (rn f m) (rn f u) (rn f g) (rn f old).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename,payload_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply payload_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma output_subst p k t b m u g old f:subst_formula f (output p k t b m u g old)=output (sub f p) (st f k) (st f t) (st f b) (st f m) (st f u) (st f g) (st f old).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,payload_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply payload_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma output_ext p q k t b m u g old (E:forall j,p j=q j):output p k t b m u g old=output q k t b m u g old.
Proof. unfold output;rewrite (E 4);f_equal;apply payload_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma output_bounded p k t b m u g old:bounded (output p k t b m u g old).
Proof. apply exists_bounded;unfold payload,copied,ArithmeticRankedSubstitutionResult.payload,ArithmeticRankedSubstitutionResult.fits,ArithmeticRankedSubstitutionResult.bounds;repeat first [apply bounded_and|apply bounded_imp|apply bounded_or|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition pack G p k t b m u g old l h (P:derives G (ArithmeticRankedSubstitutionResult.payload p m u g old l h)) (C:derives G (copied p k t b l)):derives G (output p k t b m u g old).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ P)) as M;eapply (ArithmeticWitnessAssignments.witnesses G 2 (p 4) _ (fun i=>nth i [h;l] Zero)).
 - intros [|[|i]] j;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 9;m;u;l;g;h] 5 M)|exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 9;m;u;l;g;h] 3 M)].
 - rewrite payload_subst,!assign_up,(payload_ext _ p _ _ _ _ _ _ _ _ _ (fun i=>assign_up 2 (fun i=>nth i [h;l] Zero) (p i)));apply and_intro;assumption.
Defined.
Definition open_output G p k t b m u g old X (O:derives G (output p k t b m u g old))
 (use:forall K f l h,ext G K f->derives K (payload (ren f p) (rn f k) (rn f t) (rn f b) (rn f m) (rn f u) (rn f g) (rn f old) l h)->derives K (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact O];unfold raise;eapply (use _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
End ArithmeticStampCopyResult.
Print Assumptions ArithmeticStampCopyResult.pack.
