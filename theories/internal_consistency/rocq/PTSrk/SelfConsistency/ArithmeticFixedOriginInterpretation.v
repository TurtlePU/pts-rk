(** Interpret fixed-origin evidence using the actual constructed prefix.
    The amount-dependent context model and insertion fact are conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOffsetContextData ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetResults ArithmeticFixedOriginSyntax
 ArithmeticFixedOriginOperations.
Module ArithmeticFixedOriginInterpretation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticFixedOriginSyntax.ArithmeticFixedOriginSyntax.
Definition seed P:=ArithmeticOffsetContextData.seed (contexts P).
Lemma seed_rename P f : rename_term f (seed P)=seed (rename_parameters f P). Proof. reflexivity. Qed.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Definition basis G P m D d u V (HP:derives G (conditions P))
 (HE:derives G (entry P m D d u V)) :
 derives G (fact (scope_table P) (Succ (scope_bound P)) Context [m;D]).
Proof.
 pose proof (push 2 (src_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite conditions_rename in PHP.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 eapply (ArithmeticTypingOffsetCarrier.typed_context _ (up_parameters 2 P));[relax PHP|eapply and_left;apply here].
Defined.
Definition typed G P m D d E u V (HP:derives G (conditions P))
 (HA:derives G (Le d (amount P)))
 (HS:derives G (ArithmeticTypedOffsetPrefix.state P m D d E))
 (HB:derives G (Le E (seed P)))
 (HE:derives G (entry P m D d u V)) :
 derives G (ArithmeticTypingOffsetResults.result P (Add m d) E u V).
Proof.
 pose proof (basis G P m D d u V HP HE) as SC.
 pose proof (renaming _ _ Datatypes.S SC) as PSC;rewrite fact_rename in PSC;cbn [map rename_term] in PSC.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTypedOffsetPrefix.state_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite order_rename,seed_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite entry_rename in PHE.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P d HP HA)|].
 unfold shift_formula;rewrite ArithmeticTypingOffsetResults.result_rename;cbn [rename_term].
 eapply (ArithmeticFixedOriginOperations.typed _ (rename_parameters Datatypes.S P));
 [eapply and_right;apply here| |relax PHE].
 eapply (ArithmeticTypedOffsetPrefix.realize _ (ArithmeticTypingOffsetReamount.at_amount (rename_parameters Datatypes.S P) (shift_term d) (Var 0)));
 [eapply and_right;apply here|relax PSC|relax PHS|relax PHB].
Defined.
End ArithmeticFixedOriginInterpretation.
Print Assumptions ArithmeticFixedOriginInterpretation.typed.
