(** Bounded source-size induction. Both proper source subterms may be
    queried at their actual types in the same original context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticRankStampNodes ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedSpineChoice ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedSpineInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation choice:=ArithmeticFusedSelectedSpineChoice.choice. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition input X n D t T:=And (nf (obs X)n t)(ty (obs X)n D t T).
Definition point X n D Z t T:=Imp(input X n D t T)(choice X Z t T).
Definition entry X n D Z t:=ArithmeticBoundedQuantifierBlocks.alls 1 (width X)(point (lift 1 X)(up 1 n)(up 1 D)(up 1 Z)(up 1 t)(Var 0)).
Definition property X n D Z:=entry (ren S X)(shift_term n)(shift_term D)(shift_term Z)(Var 0).
Definition prior X n D Z t:=before (property X n D Z) t.
Lemma input_ren X n D t T f:rename_formula f(input X n D t T)=input(ren f X)(rn f n)(rn f D)(rn f t)(rn f T).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma input_sub X n D t T f:subst_formula f(input X n D t T)=input(sub f X)(st f n)(st f D)(st f t)(st f T).
Proof. unfold input;cbn [subst_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma point_ren X n D Z t T f:rename_formula f(point X n D Z t T)=point(ren f X)(rn f n)(rn f D)(rn f Z)(rn f t)(rn f T).
Proof. unfold point;cbn [rename_formula];rewrite input_ren,ArithmeticFusedSelectedSpineChoice.choice_ren;reflexivity. Qed.
Lemma point_sub X n D Z t T f:subst_formula f(point X n D Z t T)=point(sub f X)(st f n)(st f D)(st f Z)(st f t)(st f T).
Proof. unfold point;cbn [subst_formula];rewrite input_sub,ArithmeticFusedSelectedSpineChoice.choice_sub;reflexivity. Qed.
Lemma entry_ren X n D Z t f:rename_formula f(entry X n D Z t)=entry(ren f X)(rn f n)(rn f D)(rn f Z)(rn f t).
Proof. unfold entry;rewrite all_block_rename,point_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma entry_sub X n D Z t f:subst_formula f(entry X n D Z t)=entry(sub f X)(st f n)(st f D)(st f Z)(st f t).
Proof. unfold entry;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift,!lifted_up;reflexivity. Qed.
Lemma property_inst X n D Z t:inst t (property X n D Z)=entry X n D Z t.
Proof. unfold property,inst;rewrite entry_sub,sub_shift,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren X n D Z f:rename_formula (lift_rename f)(property X n D Z)=property (ren f X)(rn f n)(rn f D)(rn f Z).
Proof. unfold property;rewrite entry_ren,ren_shift,!rename_shift;reflexivity. Qed.
Lemma prior_ren X n D Z t f:rename_formula f(prior X n D Z t)=prior (ren f X)(rn f n)(rn f D)(rn f Z)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma past_eq X n D Z:past (property X n D Z)=prior(ren S X)(shift_term n)(shift_term D)(shift_term Z)(Var 0).
Proof. unfold past,insert;rewrite property_ren;reflexivity. Qed.
Lemma entry_bounded X n D Z t:bounded (entry X n D Z t).
Proof. apply alls_bounded;unfold point,input,choice,app_head,ArithmeticFusedSelectedSpineChoice.available;
 repeat first [apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply exists_bounded|constructor]. Qed.
Definition use_entry G X n D Z t T (R:derives G(entry X n D Z t))(I:derives G(input X n D t T)):derives G(choice X Z t T).
Proof.
 assert (B:derives G(Le T(width X))) by (apply ArithmeticRankStampNodes.capacity,ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 (and_right _ _ _ I))).
 pose proof (assigned 1 G _ _ (fun _=>T) ltac:(intros;exact B) R) as e;rewrite point_sub,assign_lift,!assign_up in e;exact (imp_elim _ _ _ e I).
Defined.
Definition child G X n D Z t u T (R:derives G(prior X n D Z t))(LT:derives G(Le(Succ u)t))(I:derives G(input X n D u T)):derives G(choice X Z u T).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ _ _ R LT) as line;rewrite property_inst in line;exact (use_entry _ _ _ _ _ _ _ line I). Defined.
Definition step G X n D Z:=forall J f t T,mv G J f->derives J(prior (ren f X)(rn f n)(rn f D)(rn f Z)t)->
 derives J(input (ren f X)(rn f n)(rn f D)t T)->derives J(choice (ren f X)(rn f Z)t T).
Theorem all_rows G X n D Z (go:step G X n D Z):derives G (All(property X n D Z)).
Proof.
 eapply (ArithmeticStrongInduction.course_of_values G (property X n D Z) (entry_bounded (ren S X)(shift_term n)(shift_term D)(shift_term Z)(Var 0))).
 apply all_intro,imp_intro;unfold property,entry at 2;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose (c:=fun i=>1+i);pose (f:=fun i=>1+S i).
 match goal with |-derives ?K _=>assert (m:mv G K f) end.
 { intros A h;apply under;pose proof (renaming _ _ S h) as r;pose proof (push 1 (shift_term(width X)) _ _ (under _ (past(property X n D Z)) _ r)) as u.
   unfold raise in u;rewrite ArithmeticDomainSyntax.rename_formula_comp in u;exact u. }
 assert (xx:lift 1 (ren S X)=ren f X) by (unfold lift,f;rewrite ren_comp;reflexivity).
 match goal with |-derives ?K _=>set (J:=K);change (derives J (choice (lift 1 (ren S X))(up 1(shift_term Z))(up 1(Var 0))(Var 0))) end.
 rewrite xx;unfold up,shift_term;rewrite !(rename_term_comp Z).
 eapply (go _ f (up 1(Var 0))(Var 0) m);[|].
 - unfold J;apply under;pose proof (push 1 (shift_term(width X)) _ _ (here (map shift_formula G)(past(property X n D Z)))) as hp.
   set (Ctx:=context 1 (shift_term(width X)) (past(property X n D Z)::map shift_formula G)) in hp.
   unfold raise in hp;rewrite past_eq,prior_ren,ren_comp in hp;unfold shift_term in hp;rewrite !rename_term_comp in hp;exact hp.
 - assert (given:derives J (input (lift 1(ren S X))(up 1(shift_term n))(up 1(shift_term D))(up 1(Var 0))(Var 0))) by (unfold J;apply here).
   unfold up,shift_term in given;rewrite xx,!rename_term_comp in given;exact given.
Qed.
Theorem run G X n D Z t T (S0:step G X n D Z)(I:derives G(input X n D t T)):derives G(choice X Z t T).
Proof. pose proof (all_elim G _ t (all_rows G X n D Z S0)) as line;rewrite property_inst in line;exact (use_entry _ _ _ _ _ _ _ line I). Qed.
End ArithmeticFusedSelectedSpineInduction.
Print Assumptions ArithmeticFusedSelectedSpineInduction.run.
