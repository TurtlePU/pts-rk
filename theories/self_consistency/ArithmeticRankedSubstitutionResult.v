(** A raw replacement produces a graded stamp of bounded numeric size. A
    newly introduced lambda head retains the selected argument's rank cap. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSubstitutionResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition fits B t l:=ArithmeticRawExponentBudget.result Zero (ArithmeticNumericEnvelopes.ambient B) t l.
Definition bounds cap g old h:=And (Or (Eq h Zero) (Eq h one)) (Imp (Eq h one) (Or (Eq old one) (Le g cap))).
Definition payload (p:fs) m u g old l h:=And (fits (p 8) u l) (And (mark (p 5) (p 4) (p 9) m u l g h) (bounds (p 9) g old h)).
Definition output (p:fs) m u g old:=exists_block 2 (p 4) (payload (ren (fun i=>2+i) p) (up 2 m) (up 2 u) (up 2 g) (up 2 old) (Var 1) (Var 0)).
Lemma payload_rename p m u g old l h f:rename_formula f (payload p m u g old l h)=payload (ren f p) (rename_term f m) (rename_term f u) (rename_term f g) (rename_term f old) (rename_term f l) (rename_term f h).
Proof. unfold payload,fits,bounds;cbn [rename_formula];rewrite ArithmeticRawExponentBudget.result_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma payload_subst p m u g old l h f:subst_formula f (payload p m u g old l h)=payload (sub f p) (subst_term f m) (subst_term f u) (subst_term f g) (subst_term f old) (subst_term f l) (subst_term f h).
Proof. unfold payload,fits,bounds;cbn [subst_formula];rewrite ArithmeticRawExponentBudget.result_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity. Qed.
Lemma payload_ext p q m u g old l h (E:forall j,p j=q j):payload p m u g old l h=payload q m u g old l h.
Proof. unfold payload;repeat rewrite E;reflexivity. Qed.
Lemma output_rename p m u g old f:rename_formula f (output p m u g old)=output (ren f p) (rename_term f m) (rename_term f u) (rename_term f g) (rename_term f old).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename,payload_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply payload_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma output_subst p m u g old f:subst_formula f (output p m u g old)=output (sub f p) (subst_term f m) (subst_term f u) (subst_term f g) (subst_term f old).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,payload_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply payload_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma output_ext p q m u g old (E:forall j,p j=q j):output p m u g old=output q m u g old.
Proof. unfold output;rewrite (E 4);f_equal;apply payload_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma output_bounded p m u g old:bounded (output p m u g old).
Proof. apply exists_bounded;unfold payload,fits,bounds;repeat first [apply bounded_and|apply bounded_imp|apply bounded_or|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition pack G p m u g old l h (F:derives G (fits (p 8) u l)) (M:derives G (mark (p 5) (p 4) (p 9) m u l g h)) (B:derives G (bounds (p 9) g old h)):derives G (output p m u g old).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 2 (p 4) _ (fun i=>nth i [h;l] Zero)).
 - intros [|[|i]] j;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 9;m;u;l;g;h] 5 M)|exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 9;m;u;l;g;h] 3 M)].
 - rewrite payload_subst,!assign_up,(payload_ext _ p _ _ _ _ _ _ (fun i=>assign_up 2 (fun i=>nth i [h;l] Zero) (p i)));apply and_intro;[exact F|apply and_intro;assumption].
Defined.
Definition close G p m u g old l h (P:derives G (payload p m u g old l h)):derives G (output p m u g old).
Proof. eapply pack;[eapply and_left;exact P|eapply and_left;eapply and_right;exact P|do 2 eapply and_right;exact P]. Defined.
Definition open_output G p m u g old X (O:derives G (output p m u g old))
 (use:forall K f l h,ext G K f->derives K (payload (ren f p) (rename_term f m) (rename_term f u) (rename_term f g) (rename_term f old) l h)->derives K (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact O];unfold raise;eapply (use _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition own G cap g h (F:derives G (Or (Eq h Zero) (Eq h one))):derives G (bounds cap g h h).
Proof. apply and_intro;[exact F|apply imp_intro,or_left,here]. Defined.
End ArithmeticRankedSubstitutionResult.
Print Assumptions ArithmeticRankedSubstitutionResult.pack.
