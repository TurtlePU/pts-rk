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
From PTSrk.SelfConsistency Require Import ArithmeticIteratedNormalTotality ArithmeticTypedEnvironmentSyntax ArithmeticIteratedEnvironmentNext ArithmeticEnvironmentAppendShiftSyntax ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticIteratedNormalConstruction.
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
Definition represented_bound G P d E H (HR:derives G (represented P d E H)) :
 derives G (Le H (append_bound P)).
Proof.
 unfold represented in HR;eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (completion_bound P));[|exact HR].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
 exact (ArithmeticEnvironmentAppendShiftSyntax.append_field _ (append_parameters (up_parameters 2 P))
  (Var 1) (Var 0) (ArithmeticClauseFormula.up 2 H) 2
  (and_right _ _ _ (and_right _ _ _ (here _ _)))).
Defined.
Definition point P N d n k E H:=And (represented P d E H)
 (And (ArithmeticTypedEnvironmentSyntax.scoped N (Add n d) (Add k d) H) (environment N (Add n d) H)).
Definition certificate P N d n k E:=BEx (append_bound P)
 (point (rename_parameters S P) (ArithmeticHereditaryNormalSetup.rename_parameters S N)
 (shift_term d) (shift_term n) (shift_term k) (shift_term E) (Var 0)).
Lemma point_rename P N d n k E H f : rename_formula f (point P N d n k E H)=point
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f H).
Proof. unfold point;cbn [rename_formula];rewrite represented_rename,ArithmeticTypedEnvironmentSyntax.scoped_rename,environment_rename;reflexivity. Qed.
Lemma point_subst P N d n k E H f : subst_formula f (point P N d n k E H)=point
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f N)
 (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f H).
Proof. unfold point;cbn [subst_formula];rewrite represented_subst,ArithmeticTypedEnvironmentSyntax.scoped_subst,environment_subst;reflexivity. Qed.
Lemma point_bounded P N d n k E H : bounded (point P N d n k E H).
Proof. apply bounded_and;[apply represented_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.scoped_bounded|apply environment_bounded]]. Qed.
Lemma certificate_bounded P N d n k E : bounded (certificate P N d n k E).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma certificate_rename P N d n k E f : rename_formula f (certificate P N d n k E)=certificate
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,
 ArithmeticHereditaryNormalSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition from_original G P N d n k E H (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E))
 (HD:derives G (Le d (base_bound P))) (RH:derives G (represented P d E H))
 (SH:derives G (scoped P (Add n d) (Add k d) H)) : derives G (point P N d n k E H).
Proof.
 apply and_intro;[exact RH|apply and_intro].
 - exact (export_fact G P N ArithmeticHereditaryProgram.EnvScope [Add n d;Add k d;H] MP MN HC SH).
 - exact (ArithmeticIteratedNormalTotality.normal_output G P N d n k E H MP MN HC SE NE HD
   (represented_bound G P d E H RH) RH).
Defined.
Definition introduce G P N d n k E H (HP:derives G (point P N d n k E H)) :
 derives G (certificate P N d n k E).
Proof.
 apply (ex_intro _ _ H);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,
 parameters_inst,ArithmeticHereditaryNormalSetup.parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact (represented_bound G P d E H (and_left _ _ _ HP))|exact HP].
Defined.
Definition construct G P N d n k E (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E))
 (HD:derives G (Le d (base_bound P))) : derives G (certificate P N d n k E).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
 pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 pose proof (renaming _ _ S NE) as PE;rewrite environment_rename in PE.
 pose proof (renaming _ _ S HD) as PD;cbn [rename_formula] in PD.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G P d n k E MP HD SE)|].
 unfold shift_formula;rewrite certificate_rename.
 eapply introduce,from_original;[relax PM|relax PN|relax PC|relax PS|relax PE|relax PD|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition next_point P N d n k E L F:=And
 (ArithmeticHereditaryFacts.fact (ArithmeticHereditaryNormalSetup.worker_table N)
  (Succ (ArithmeticHereditaryNormalSetup.worker_bound N)) ArithmeticHereditaryProgram.EnvShift [L;F])
 (point P N (Succ d) n k E (ArithmeticLiftedEnvironmentSyntax.lifted F)).
Definition next P N d n k E L:=BEx (target_bound P)
 (next_point (rename_parameters S P) (ArithmeticHereditaryNormalSetup.rename_parameters S N)
 (shift_term d) (shift_term n) (shift_term k) (shift_term E) (shift_term L) (Var 0)).
Lemma next_point_rename P N d n k E L F f : rename_formula f (next_point P N d n k E L F)=next_point
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f L) (rename_term f F).
Proof. unfold next_point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,point_rename;
 cbn [rename_term map];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma next_point_subst P N d n k E L F f : subst_formula f (next_point P N d n k E L F)=next_point
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f N)
 (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f L) (subst_term f F).
Proof. unfold next_point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,point_subst;
 cbn [subst_term map];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma next_bounded P N d n k E L : bounded (next P N d n k E L).
Proof. apply bounded_ex,bounded_and;[apply ArithmeticHereditaryFacts.fact_bounded|apply point_bounded]. Qed.
Lemma next_rename P N d n k E L f : rename_formula f (next P N d n k E L)=next
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f N)
 (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f L).
Proof. unfold next,BEx;cbn [rename_formula];rewrite next_point_rename,parameters_shift,
 ArithmeticHereditaryNormalSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce_next G P N d n k E L F (BF:derives G (Le F (target_bound P)))
 (HP:derives G (next_point P N d n k E L F)) : derives G (next P N d n k E L).
Proof.
 apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero];rewrite next_point_subst,
 parameters_inst,ArithmeticHereditaryNormalSetup.parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;assumption.
Defined.
Definition next_from_original G P N d n k E L F (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E))
 (HD:derives G (Le (Succ d) (base_bound P)))
 (RH:derives G (represented P (Succ d) E (ArithmeticLiftedEnvironmentSyntax.lifted F)))
 (SH:derives G (scoped P (Succ (Add n d)) (Succ (Add k d)) (ArithmeticLiftedEnvironmentSyntax.lifted F)))
 (HS:derives G (envshift P L F)) : derives G (next_point P N d n k E L F).
Proof.
 apply and_intro;[exact (export_fact G P N ArithmeticHereditaryProgram.EnvShift [L;F] MP MN HC HS)|].
 eapply from_original;[exact MP|exact MN|exact HC|exact SE|exact NE|exact HD|exact RH|].
 eapply transport;[|exact SH];split;[apply symmetry,arithmetic,addition_successor|split;
 [apply symmetry,arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition construct_next G P N d n k E L (MP:derives G (conditions P))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N)) (HC:derives G (covers P N))
 (SE:derives G (source_scoped P n k E)) (NE:derives G (environment N n E))
 (HD:derives G (Le (Succ d) (base_bound P))) (RL:derives G (represented P d E L)) :
 derives G (next P N d n k E L).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PN.
 pose proof (renaming _ _ S HC) as PC;rewrite covers_rename in PC.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 pose proof (renaming _ _ S NE) as PE;rewrite environment_rename in PE.
 pose proof (renaming _ _ S HD) as PD;cbn [rename_formula rename_term] in PD.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentNext.construct_next G P d n k E L MP HD SE RL)|].
 unfold shift_formula;rewrite next_rename.
 eapply introduce_next;[eapply and_left;apply here|].
 eapply next_from_original;[relax PM|relax PN|relax PC|relax PS|relax PE|relax PD|
 eapply and_left;eapply and_right;apply here|do 3 eapply and_right;apply here|
 eapply and_left;do 2 eapply and_right;apply here].
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=IteratedEnvironmentParameters (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) in let N:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) in Imp (conditions P) (Imp (ArithmeticHereditaryNormalSetup.conditions N) (Imp (covers P N) (Imp (source_scoped P (Var 2) (Var 1) (Var 0)) (Imp (environment N (Var 2) (Var 0)) (Imp (Le (Var 3) (base_bound P)) (certificate P N (Var 3) (Var 2) (Var 1) (Var 0))))))))))))))))))))))))))))))))))))).
Proof. do 29 apply all_intro;do 6 apply imp_intro;eapply construct;[apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition next_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=IteratedEnvironmentParameters (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) in let N:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) in Imp (conditions P) (Imp (ArithmeticHereditaryNormalSetup.conditions N) (Imp (covers P N) (Imp (source_scoped P (Var 3) (Var 2) (Var 1)) (Imp (environment N (Var 3) (Var 1)) (Imp (Le (Succ (Var 4)) (base_bound P)) (Imp (represented P (Var 4) (Var 1) (Var 0)) (next P N (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))))))))))))))))))))))))))))))))))).
Proof. do 30 apply all_intro;do 7 apply imp_intro;eapply construct_next;[apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticIteratedNormalConstruction.
Print Assumptions ArithmeticIteratedNormalConstruction.represented_bound.
Print Assumptions ArithmeticIteratedNormalConstruction.construct.
Print Assumptions ArithmeticIteratedNormalConstruction.construct_next.
Print Assumptions ArithmeticIteratedNormalConstruction.universal.
Print Assumptions ArithmeticIteratedNormalConstruction.next_universal.
