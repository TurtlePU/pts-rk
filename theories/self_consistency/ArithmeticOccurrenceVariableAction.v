(** Invert an actual move on a variable. A selected variable has the exact
    replacement raw and decoration, with the numeral recognized at the real
    cutoff. The other branches return a variable with its old decoration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards ArithmeticStampCopyViews ArithmeticOccurrenceCopyDescent ArithmeticLiftedPassCases ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceVariableAction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticHornCases.ArithmeticHornCases ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Definition num (p:fs) c k:=ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) Natural [c;k].
Definition result G p k x e l c u a Z:=forall J g,ext G J g->
 (forall y,derives J (Eq(rn g u)(var y))->derives J (Eq(rn g a)(rn g l))->derives J (rename_formula g Z))*
 (derives J (num (ren g p)(rn g c)(rn g k))->derives J (Eq(rn g u)(rn g x))->derives J (Eq(rn g a)(rn g e))->derives J (rename_formula g Z)).
Definition branch_at G p k x e c l u a Z q (M:derives G (models p))(S:derives G (moves p k x e (var c) l u a))(go:result G p k x e l c u a Z):
 branch (clause q) G (p 0)(p 1)(Succ(p 0))(invoke Substitute [k;x;var c;u]) Z.
Proof.
 unfold branch,raise;pose (g:=fun i=>local_count(clause q)+i).
 match goal with |-derives (?F::?J) _=>pose (C:=F::J);pose (m:=ArithmeticSourceModelWitnesses.under_block (local_count(clause q)) G (p 0) F);pose proof (here J F) as row end.
 destruct (go C g m) as [kept selected].
 pose proof (m _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm;pose proof (m _ S) as ss;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticArgumentPruning.unary_rename in ss.
 pose proof (ArithmeticClauseArguments.argument C (clause q)(p 1)(Succ(p 0)) Substitute [Var 0;Var 1;var(Var 2);output q][k;x;var c;u] 0 (head_exact q) row) as cut.
 pose proof (ArithmeticClauseArguments.argument C (clause q)(p 1)(Succ(p 0)) Substitute [Var 0;Var 1;var(Var 2);output q][k;x;var c;u] 1 (head_exact q) row) as repl.
 pose proof (ArithmeticClauseArguments.argument C (clause q)(p 1)(Succ(p 0)) Substitute [Var 0;Var 1;var(Var 2);output q][k;x;var c;u] 2 (head_exact q) row) as raw;cbn [nth] in raw;unfold up in raw;rewrite ArithmeticArgumentPruning.unary_rename in raw.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ raw) as ce;pose proof (output_equation C q (p 1)(Succ(p 0)) k x c u row) as eq.
 pose proof (input_fact C q (p 1)(Succ(p 0))(invoke Substitute [k;x;var c;u]) row) as nf.
 assert (NN:derives C (num (ren g p)(rn g c)(number q))) by (eapply ArithmeticFactTransport.transport;[|exact nf];repeat first [split|exact tt|apply eq_reflexivity|exact ce]).
 destruct q.
 - eapply (kept (Var 2));[apply symmetry;exact eq|apply symmetry;eapply (ArithmeticStampCopyViews.retained_variable _ (rn g(p 2))(rn g(p 3))(rn g(p 0))(rn g(p 1))(rn g(p 0))(rn g(p 1)) _ _ _ _ _ (Var 3));[eapply and_left;exact mm|eapply and_left;exact mm|eapply and_right;exact mm|eapply and_right;exact ss|exact NN|]].
   apply imp_intro;eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under;eapply right_equality;[exact cut|eapply and_left;exact (ArithmeticClauseArguments.tests _ _ _ _ _ row)]|apply here].
 - assert (N:derives C (num (ren g p)(rn g c)(rn g k))) by (eapply ArithmeticFactTransport.transport;[|exact NN];repeat first [split|exact tt|apply eq_reflexivity|exact cut]).
   apply selected;[exact N|eapply transitivity;[apply symmetry;exact eq|exact repl]|apply symmetry;eapply (ArithmeticStampCopyViews.selected_variable _ (rn g(p 2))(rn g(p 3))(rn g(p 0))(rn g(p 1))(rn g(p 0))(rn g(p 1)));[eapply and_left;exact mm|eapply and_left;exact mm|eapply and_right;exact mm|eapply and_right;exact ss|exact N]].
 - eapply (kept (Var 3));[apply symmetry;exact eq|apply symmetry;eapply (ArithmeticStampCopyViews.retained_variable _ (rn g(p 2))(rn g(p 3))(rn g(p 0))(rn g(p 1))(rn g(p 0))(rn g(p 1)) _ _ _ _ _ (Succ(Var 4)));[eapply and_left;exact mm|eapply and_left;exact mm|eapply and_right;exact mm|eapply and_right;exact ss|exact NN|]].
   apply imp_intro;eapply ArithmeticSubstitutionVariableGuards.strict_equal;[apply under;apply ArithmeticSuccessorDeductions.successor_monotone;eapply left_equality;[exact cut|eapply and_left;exact (ArithmeticClauseArguments.tests _ _ _ _ _ row)]|apply symmetry,here].
Defined.
Theorem copy G p k x e c l u a Z (M:derives G (models p))(S:derives G (moves p k x e (var c) l u a))(go:result G p k x e l c u a Z):derives G Z.
Proof. eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.substitution_invert G TVar (p 0)(p 1)(Succ(p 0)) k x c u (and_left _ _ _ M)(and_left _ _ _ S))].
 change (branches [subst_below;subst_selected;subst_above] G (p 0)(p 1)(Succ(p 0))(invoke Substitute[k;x;var c;u]) Z);split;[exact (branch_at G p k x e c l u a Z Below M S go)|split;[exact (branch_at G p k x e c l u a Z Selected M S go)|split;[exact (branch_at G p k x e c l u a Z Above M S go)|exact tt]]].
Qed.
Theorem sweep G p n c l u a (M:derives G (ArithmeticLiftedPassConstructors.tables p))(E:derives G (ArithmeticLiftedPassConstructors.seen p n (var c) l u a)):derives G (And (Eq u (var c))(Eq a l)).
Proof.
 eapply (ArithmeticLiftedPassCases.invert G p n (var c) l u a);[exact M|exact E|];intros J g m k s en et el eu ea data;rewrite ArithmeticArgumentPruning.unary_rename in et;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 destruct k as [[]|[]|[]|];try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 apply and_intro;eapply transitivity;[apply symmetry;exact eu|exact et|apply symmetry;exact ea|exact el].
Qed.
End ArithmeticOccurrenceVariableAction.
Print Assumptions ArithmeticOccurrenceVariableAction.copy.
Print Assumptions ArithmeticOccurrenceVariableAction.sweep.
