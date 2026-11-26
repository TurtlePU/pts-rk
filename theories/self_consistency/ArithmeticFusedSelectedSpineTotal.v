(** Every original normal, typed application has a finite source row.
    The induction follows both proper subterms even when the operator
    itself is an application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticOriginalApplicationOccurrences ArithmeticFusedZeroHead
 ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedSpineRows
 ArithmeticFusedSelectedSpineView ArithmeticFusedSelectedSpineChoice ArithmeticFusedSelectedSpineJoin ArithmeticFusedSelectedSpineInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedSpineTotal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticFusedSelectedSpineSyntax.ArithmeticFusedSelectedSpineSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp).
Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation choice:=ArithmeticFusedSelectedSpineChoice.choice. Local Abbreviation available:=ArithmeticFusedSelectedSpineChoice.available.
Local Abbreviation prior:=ArithmeticFusedSelectedSpineInduction.prior. Local Abbreviation input:=ArithmeticFusedSelectedSpineInduction.input.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition available_equal G X Z t u T (E:derives G(Eq t u))(H:derives G(available X Z t T)):derives G(available X Z u T).
Proof.
 pose proof (eq_subst G t u (available (ren S X)(shift_term Z)(Var 0)(shift_term T)) E) as v.
 unfold inst in v;rewrite !ArithmeticFusedSelectedSpineChoice.available_sub,!sub_shift,!instantiate_shift_term in v;exact (v H).
Defined.
Definition application G X S1 n D Z t T f x
 (M:derives G(ready X))(F:derives G(frame S1 X))(S:derives G(model X n D Z))(H:derives G(prior X n D Z t))
 (I:derives G(input X n D t T))(E:derives G(Eq t(app f x))):derives G(available X Z t T).
Proof.
 assert (data:derives G(input X n D (app f x) T)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact I]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact I]];
   repeat first [split|exact tt|apply eq_reflexivity|exact E]. }
 eapply (ArithmeticOriginalApplicationOccurrences.original G X S1 n D f x T);[exact M|exact F|eapply and_left;exact data|eapply and_right;exact data|].
 intros K g o m src;rewrite ArithmeticFusedSelectedSpineChoice.available_ren.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
 pose proof (m _ H) as ih;rewrite ArithmeticFusedSelectedSpineInduction.prior_ren in ih.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e.
 pose (syntax:=and_left _ _ _ src);pose (both:=ArithmeticFusedZeroHead.children K (obs(ren g X))AppNode(rn g n)(rn g f)(rn g x)(and_left _ _ _ mm)(and_left _ _ _ syntax)).
 eapply available_equal;[apply symmetry;exact e|eapply (ArithmeticFusedSelectedSpineJoin.children K (ren g X)(rn g n)(rn g D)(rn g Z)(rn g f)(rn g x)(rn g T)o mm ss src)].
 - eapply ArithmeticFusedSelectedSpineInduction.child;[exact ih|eapply right_equality;[apply symmetry;exact e|apply first_bound]|apply and_intro;[exact (ArithmeticFusedZeroHead.first K (obs(ren g X))AppNode(rn g n)(rn g f)(rn g x)(and_left _ _ _ mm)(and_left _ _ _ syntax))|field syntax]].
 - eapply ArithmeticFusedSelectedSpineInduction.child;[exact ih|eapply right_equality;[apply symmetry;exact e|apply second_bound]|apply and_intro;[eapply and_right;exact both|field syntax]].
Defined.
Definition open_app G t Z (H:derives G(app_head t))
 (go:forall K g f x,mv G K g->derives K(Eq(rn g t)(app f x))->derives K(rename_formula g Z)):derives G Z.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition node G X S1 n D Z t T
 (M:derives G(ready X))(F:derives G(frame S1 X))(S:derives G(model X n D Z))(H:derives G(prior X n D Z t))
 (I:derives G(input X n D t T)):derives G(choice X Z t T).
Proof.
 eapply or_elim;[exact (classical G (app_head t))|apply or_right|apply or_left,here].
 eapply open_app;[apply here|];intros K g f x m E;rewrite ArithmeticFusedSelectedSpineChoice.available_ren.
 pose (both:=fun U (v:derives G U)=>m U (under _ _ _ v)).
 pose proof (both _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (both _ F) as ff;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ff.
 pose proof (both _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
 pose proof (both _ H) as hh;rewrite ArithmeticFusedSelectedSpineInduction.prior_ren in hh.
 pose proof (both _ I) as ii;rewrite ArithmeticFusedSelectedSpineInduction.input_ren in ii.
 eapply application;[exact mm|exact ff|exact ss|exact hh|exact ii|exact E].
Defined.
Theorem total G X S1 n D Z t T (M:derives G(ready X))(F:derives G(frame S1 X))(S:derives G(model X n D Z))
 (I:derives G(input X n D t T)):derives G(choice X Z t T).
Proof.
 eapply ArithmeticFusedSelectedSpineInduction.run;[|exact I].
 intros K g u U m ih src;pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 pose proof (m _ F) as ff;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ff.
 pose proof (m _ S) as ss;rewrite ArithmeticFusedSelectedSpineTable.model_ren in ss.
 eapply node;[exact mm|exact ff|exact ss|exact ih|exact src].
Qed.
End ArithmeticFusedSelectedSpineTotal.
Print Assumptions ArithmeticFusedSelectedSpineTotal.total.
