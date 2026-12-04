(** Compare the actual recursively produced beta type with the naturality
    output using original substitution and ReadN functionality inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackWitness ArithmeticReadbackFunctionality ArithmeticSubstitutionFunctionality ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks ArithmeticElementaryNormalTypeNaturality
 ArithmeticElementaryNaturalityResult ArithmeticElementaryTypingApplication.
Module ArithmeticElementaryTypeAlignment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticElementaryTypingApplication.ArithmeticElementaryTypingApplication.
(** Fields 0--18 are the naturality inputs; 19--21 are the recursive
    substitution output, its actual ReadN certificate and the resulting type. *)
Definition comparison (f:nat->term):=And
 (fact (f 16) (Succ (f 15)) Substitute [Zero;f 9;f 8;f 19])
 (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.ReadN [f 0;f 19;f 20;f 21]).
Lemma comparison_rename f rho : rename_formula rho (comparison f)=comparison (fun z=>rename_term rho (f z)).
Proof. unfold comparison;cbn [rename_formula];rewrite fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition from_certificates G f s c (HM:derives G (models f)) (HC:derives G (comparison f))
 (HS:derives G (fact (f 16) (Succ (f 15)) Substitute [Zero;f 9;f 8;s]))
 (HR:derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.ReadN [f 0;s;c;f 10])) :
 derives G (Eq (f 21) (f 10)).
Proof.
 pose proof (ArithmeticSubstitutionFunctionality.substitution_unique G (f 15) (f 16) Zero (f 9) (f 8) s (f 19)
 (and_left _ _ _ HM) HS (and_left _ _ _ HC)) as ES.
 eapply (ArithmeticReadbackFunctionality.readback_unique G true (f 17) (f 15) (f 16) (f 18)
 (f 0) (f 19) (f 20) c (f 21) (f 10));[exact (and_left _ _ _ HM)|exact (and_right _ _ _ HM)|exact (and_right _ _ _ HC)|].
 eapply ArithmeticFactTransport.transport;[|exact HR].
 split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition from_readback G f s (HM:derives G (models f)) (HC:derives G (comparison f))
 (HS:derives G (fact (f 16) (Succ (f 15)) Substitute [Zero;f 9;f 8;s]))
 (HR:derives G (ArithmeticReadbackWitness.witness (f 17) (f 18) (f 0) s (f 10))) : derives G (Eq (f 21) (f 10)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite comparison_rename in PC.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold ArithmeticReadbackWitness.witness in HR;eapply ex_elim;[exact HR|].
 eapply (from_certificates _ (fun z=>shift_term (f z)) (shift_term s) (Var 0));
 [relax PM|relax PC|relax PS|eapply and_right;apply here].
Defined.
Definition from_result G f (HM:derives G (models f)) (HC:derives G (comparison f))
 (HR:derives G (ArithmeticElementaryNaturalityResult.result (f 15) (f 16) (f 17) (f 18) (f 0) (f 9) (f 8) (f 10))) :
 derives G (Eq (f 21) (f 10)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite comparison_rename in PC.
 unfold ArithmeticElementaryNaturalityResult.result in HR;eapply ex_elim;[exact HR|].
 eapply (from_readback _ (fun z=>shift_term (f z)) (Var 0));[relax PM|relax PC| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G Q f (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs Q f))
 (HC:derives G (comparison f)) : derives G (Eq (f 21) (f 10)).
Proof.
 eapply from_result;[|exact HC|exact (ArithmeticElementaryNaturalityResult.construct G Q f HI)].
 pose proof (ArithmeticElementaryNormalTypeNaturality.destination_models G Q f HI) as HM.
 apply and_intro;[exact (and_left _ _ _ HM)|exact (and_left _ _ _ (and_right _ _ _ HM))].
Defined.
Definition typing G Q f D v (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs Q f))
 (HC:derives G (comparison f))
 (HT:derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;D;v;f 21])) :
 derives G (ArithmeticNormalizedFacts.fact (f 18) (Succ (f 17)) ArithmeticNormalizedProgram.Typing [f 0;D;v;f 10]).
Proof.
 eapply ArithmeticFactTransport.transport;[|exact HT].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact (construct G Q f HI HC)|exact tt]]]].
Defined.
Definition sentence Q:=ArithmeticQuantifierBlocks.alls 22
 (Imp (ArithmeticElementaryNormalTypeNaturality.inputs (ArithmeticHereditaryNormalSetup.up_parameters 22 Q) (fun z=>Var (21-z)))
 (Imp (comparison (fun z=>Var (21-z))) (Eq (Var 0) (Var 11)))).
Definition universal Q : derives [] (sentence Q).
Proof. unfold sentence;do 22 apply all_intro;apply imp_intro,imp_intro;
 eapply (construct _ (ArithmeticHereditaryNormalSetup.up_parameters 22 Q) (fun z=>Var (21-z)));[apply under,here|apply here]. Defined.
End ArithmeticElementaryTypeAlignment.
Print Assumptions ArithmeticElementaryTypeAlignment.construct.
Print Assumptions ArithmeticElementaryTypeAlignment.typing.
Print Assumptions ArithmeticElementaryTypeAlignment.universal.
