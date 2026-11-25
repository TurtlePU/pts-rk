(** Normality of the existing bounded-depth environment representation in one
    fixed destination model; neither representation nor worker rules change. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalEnvironmentConstructors
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero
 ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentSuccessorSyntax
 ArithmeticIteratedEnvironmentSuccessor ArithmeticLiftedEnvironmentSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedNormalSyntax.
Module ArithmeticIteratedNormalTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Import ArithmeticIteratedNormalSyntax.ArithmeticIteratedNormalSyntax.
Definition zero G P N n E (MP:derives G (conditions P))
 (NE:derives G (environment N n E)) : derives G (at_depth P N n E Zero).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S NE) as PE;rewrite environment_rename in PE.
 unfold at_depth;cbn [shift_term rename_term];apply all_intro,imp_intro,imp_intro.
 eapply transport;[|relax PE];split;[apply symmetry,arithmetic,addition_zero|split;[|exact tt]].
 apply symmetry;eapply ArithmeticIteratedEnvironmentZero.zero_identity;[relax PM|apply here].
Defined.
Definition successor_value G P N d n k E H (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HA:derives G (at_depth P N n E d))
 (BH:derives G (Le H (append_bound P))) (RH:derives G (represented P (Succ d) E H)) :
 derives G (environment N (Add n (Succ d)) H).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
 pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
 pose proof (renaming _ _ S HA) as PA;rewrite at_rename in PA.
 pose proof (renaming _ _ S BH) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ S RH) as PR;rewrite represented_rename in PR;cbn [rename_term] in PR.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G P d n k E MP
  (forget_successor G d (base_bound P) HD) SE)|].
 unfold shift_formula;rewrite environment_rename;cbn [rename_term].
 eapply successor_normal;[relax PM|relax PN|relax PC|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here| |relax PR|relax PB].
 eapply use_at;[relax PA|eapply and_left;apply here|eapply and_left;eapply and_right;apply here].
Defined.
Definition successor G P N d n k E (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HA:derives G (at_depth P N n E d)) : derives G (at_depth P N n E (Succ d)).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
 pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 pose proof (renaming _ _ S HD) as PD;cbn [rename_formula rename_term] in PD.
 pose proof (renaming _ _ S HA) as PA;rewrite at_rename in PA.
 unfold at_depth;cbn [shift_term rename_term];apply all_intro,imp_intro,imp_intro.
 eapply successor_value;[relax PM|relax PN|relax PC|relax PS|relax PD|relax PA|apply under,here|apply here].
Defined.
Definition all_normal G P N n k E (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E)) :
 derives G (All (property P N n E)).
Proof.
 apply induct;[apply property_bounded|rewrite property_inst;apply imp_intro;eapply zero;[relax MP|relax NE]|].
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
 pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor;[relax PM|relax PN|relax PC|relax PS|apply here|].
 eapply imp_elim;[apply under,here|apply forget_successor,here].
Defined.
Definition normal_output G P N d n k E H (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E))
 (HD:derives G (Le d (base_bound P))) (BH:derives G (Le H (append_bound P)))
 (RH:derives G (represented P d E H)) : derives G (environment N (Add n d) H).
Proof.
 pose proof (all_elim G _ d (all_normal G P N n k E MP MN HC SE NE)) as X;rewrite property_inst in X.
 exact (use_at G P N n E d H (imp_elim _ _ _ X HD) BH RH).
Defined.
End ArithmeticIteratedNormalTotality.
Print Assumptions ArithmeticIteratedNormalTotality.all_normal.
Print Assumptions ArithmeticIteratedNormalTotality.normal_output.
