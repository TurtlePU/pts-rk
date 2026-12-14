(** Apply the actual dependent naturality square in the literal typing rule.
    Recursive typing/normality and head-capacity premises remain local inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticReadbackWitness
 ArithmeticHereditaryNormalSetup ArithmeticTypingLocalConstructors ArithmeticQuantifierBlocks
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityResult.
Module ArithmeticElementaryTypingApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
(** f0--18 are the naturality inputs. Additional fields: D, function, domain,
    domain sort/code value, codomain sort/code value, argument identity readback. *)
Definition models (f:nat->term):=And (model (f 15) (f 16) (Succ (f 15)))
 (ArithmeticNormalizedFacts.model (f 17) (f 16) (Succ (f 15)) (f 18) (Succ (f 17))).
Lemma models_rename f rho : rename_formula rho (models f)=models (fun z=>rename_term rho (f z)).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Definition data (f:nat->term):=And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 9;f 21])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 21;unary TSort (f 22)])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [Succ (f 0);binary GExtend (f 19) (f 21);f 8;unary TSort (f 24)])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 10;unary TSort (f 24)])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Normal [f 0;f 10])
 (And (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.ReadN [f 0;f 9;f 26;f 9])
 (And (fact (f 16) (Succ (f 15)) Natural [f 22;f 23])
 (And (fact (f 16) (Succ (f 15)) Natural [f 24;f 25])
 (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [f 0;f 19;binary TApp (f 20) (f 9);f 10]) (f 17)))))))))).
Lemma data_rename f rho : rename_formula rho (data f)=data (fun z=>rename_term rho (f z)).
Proof. unfold data;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename,!fact_rename;
 cbn [map rename_term];rewrite !binary_rename,!unary_rename;
 unfold ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite binary_rename;reflexivity. Qed.
Definition function_type G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 20;binary TPi (f 21) (f 8)]).
Proof. do 0 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition argument_type G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 9;f 21]).
Proof. do 1 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition domain_type G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 21;unary TSort (f 22)]).
Proof. do 2 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition codomain_type G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [Succ (f 0);binary GExtend (f 19) (f 21);f 8;unary TSort (f 24)]).
Proof. do 3 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition result_type G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;f 19;f 10;unary TSort (f 24)]).
Proof. do 4 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition result_normal G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Normal [f 0;f 10]).
Proof. do 5 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition argument_quote G f (HD:derives G (data f)) : derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.ReadN [f 0;f 9;f 26;f 9]).
Proof. do 6 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition domain_numeral G f (HD:derives G (data f)) : derives G (fact (f 16) (Succ (f 15)) Natural [f 22;f 23]).
Proof. do 7 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition codomain_numeral G f (HD:derives G (data f)) : derives G (fact (f 16) (Succ (f 15)) Natural [f 24;f 25]).
Proof. do 8 apply and_right in HD;exact (and_left _ _ _ HD). Defined.
Definition head_bound G f (HD:derives G (data f)) : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [f 0;f 19;binary TApp (f 20) (f 9);f 10]) (f 17)).
Proof. do 9 apply and_right in HD;exact HD. Defined.
Definition output (f:nat->term):=ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing
 [f 0;f 19;binary TApp (f 20) (f 9);f 10].
Lemma output_rename f rho : rename_formula rho (output f)=output (fun z=>rename_term rho (f z)).
Proof. unfold output;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term];rewrite binary_rename;reflexivity. Qed.
Definition from_certificates G f s c (HM:derives G (models f)) (HD:derives G (data f))
 (HS:derives G (fact (f 16) (Succ (f 15)) Substitute [Zero;f 9;f 8;s]))
 (HR:derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.ReadN [f 0;s;c;f 10])) : derives G (output f).
Proof.
 exact (ArithmeticTypingLocalConstructors.application G (f 15) (f 17) (f 16) (f 18)
 (f 0) (f 19) (f 20) (f 9) (f 21) (f 8) (f 10) (f 26) (f 9) (f 22) (f 23) (f 24) (f 25) c s
 (and_right _ _ _ HM) (and_left _ _ _ HM) (function_type G f HD) (argument_type G f HD) (argument_type G f HD)
 (domain_type G f HD) (codomain_type G f HD) (result_type G f HD) (result_normal G f HD)
 (argument_quote G f HD) HR (domain_numeral G f HD) (codomain_numeral G f HD) HS (head_bound G f HD)).
Defined.
Definition from_readback G f s (HM:derives G (models f)) (HD:derives G (data f))
 (HS:derives G (fact (f 16) (Succ (f 15)) Substitute [Zero;f 9;f 8;s]))
 (HR:derives G (ArithmeticReadbackWitness.witness (f 17) (f 18) (f 0) s (f 10))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite data_rename in PD.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold ArithmeticReadbackWitness.witness in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite output_rename.
 eapply (from_certificates _ (fun z=>shift_term (f z)) (shift_term s) (Var 0));
 [relax PM|relax PD|relax PS|eapply and_right;apply here].
Defined.
Definition from_result G f (HM:derives G (models f)) (HD:derives G (data f))
 (HR:derives G (ArithmeticElementaryNaturalityResult.result (f 15) (f 16) (f 17) (f 18) (f 0) (f 9) (f 8) (f 10))) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite data_rename in PD.
 unfold ArithmeticElementaryNaturalityResult.result in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite output_rename.
 eapply (from_readback _ (fun z=>shift_term (f z)) (Var 0));[relax PM|relax PD| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G Q f (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs Q f))
 (HD:derives G (data f)) : derives G (output f).
Proof.
 eapply from_result;[|exact HD|exact (ArithmeticElementaryNaturalityResult.construct G Q f HI)].
 pose proof (ArithmeticElementaryNormalTypeNaturality.destination_models G Q f HI) as HM.
 apply and_intro;[exact (and_left _ _ _ HM)|exact (and_left _ _ _ (and_right _ _ _ HM))].
Defined.
Definition sentence Q:=ArithmeticQuantifierBlocks.alls 27
 (Imp (ArithmeticElementaryNormalTypeNaturality.inputs (ArithmeticHereditaryNormalSetup.up_parameters 27 Q) (fun z=>Var (26-z)))
 (Imp (data (fun z=>Var (26-z))) (output (fun z=>Var (26-z))))).
Definition universal Q : derives [] (sentence Q).
Proof. unfold sentence;do 27 apply all_intro;apply imp_intro,imp_intro;eapply construct;[apply under,here|apply here]. Defined.
End ArithmeticElementaryTypingApplication.
Print Assumptions ArithmeticElementaryTypingApplication.construct.
Print Assumptions ArithmeticElementaryTypingApplication.universal.
