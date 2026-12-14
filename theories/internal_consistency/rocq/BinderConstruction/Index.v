(** The substitution operand represents its own cutoff. The original
    substitution graph supplies its shifted operand under a binder. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticClauseFormula ArithmeticDiscreteOrder.
From PTSrk.SelfConsistency Require Import ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax
 ArithmeticIndexBumpValues ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticCallArguments ArithmeticWitnessAssignments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticBoundedClauseSyntax ArithmeticHornModelSubstitution.
Import ArithmeticClauseFormula.ArithmeticClauseFormula.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn := rename_term.
Local Abbreviation var := (unary TVar).
Definition entry W T k w a := And (Eq w (var a)) (fact T (Succ W) Natural [a;k]).
Definition at_index W T k w := exists_block 1 W (entry (up 1 W)(up 1 T)(up 1 k)(up 1 w)(Var 0)).
Lemma entry_sub W T k w a s : subst_formula s (entry W T k w a)=
 entry (subst_term s W)(subst_term s T)(subst_term s k)(subst_term s w)(subst_term s a).
Proof. unfold entry;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma index_sub W T k w s : subst_formula s(at_index W T k w)=
 at_index (subst_term s W)(subst_term s T)(subst_term s k)(subst_term s w).
Proof. unfold at_index;rewrite ArithmeticGroundHornSyntax.block_subst,entry_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma index_ren W T k w f : rename_formula f(at_index W T k w)=at_index(rn f W)(rn f T)(rn f k)(rn f w).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,index_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma small W T k w : bounded(at_index W T k w).
Proof. apply bounded_ex;unfold entry;apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma put G W T k w a (eq:derives G(Eq w (var a))) (num:derives G(fact T (Succ W) Natural[a;k])) :
 derives G(at_index W T k w).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 1 W _ (fun _=>a)).
 - intros;exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 num)).
 - rewrite entry_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
Lemma identifies G W T k w a (m:derives G(model W T (Succ W))) (idx:derives G(at_index W T k w))
 (num:derives G(fact T (Succ W) Natural[a;k])):derives G(Eq w (var a)).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact idx]. unfold raise;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose(p:=push 1 W G _ num);unfold raise in p;rewrite fact_rename in p.
 pose(md:=push 1 W G _ m);unfold raise in md;rewrite model_rename in md.
 eapply ArithmeticEquality.transitivity;[eapply and_left;apply here|].
 unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 eapply ArithmeticNaturalInjectivity.natural_injective;[apply under;exact md|eapply and_right;apply here|apply under;exact p].
Qed.
Lemma next_literal G W T a k w (m:derives G(model W T (Succ W)))
 (num:derives G(fact T (Succ W) Natural[a;k]))(sh:derives G(fact T (Succ W) Shift[Zero;var a;w])) :
 derives G(at_index W T (Succ k) w).
Proof.
 pose(v:=ArithmeticShiftIndexView.variable_view G W T Zero a k w m num sh).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact v]. unfold raise;rewrite index_ren.
 match goal with |-derives (?H::?C) _=>pose(h:=here C H) end.
 pose(bump:=and_right _ _ _ (and_right _ _ _ h)).
 eapply put;[eapply and_left;exact h|].
 eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity| |eapply and_left;eapply and_right;exact h].
 eapply ArithmeticIndexBumpValues.unique;[exact bump|apply or_right,and_intro;[apply zero|apply eq_reflexivity]].
Qed.
Lemma next G W T k w x (m:derives G(model W T (Succ W))) (idx:derives G(at_index W T k w))
 (sh:derives G(fact T (Succ W) Shift[Zero;w;x])) : derives G(at_index W T (Succ k) x).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact idx]. unfold raise;rewrite index_ren.
 pose(md:=push 1 W G _ m);unfold raise in md;rewrite model_rename in md.
 pose(hs:=push 1 W G _ sh);unfold raise in hs;rewrite fact_rename in hs.
 eapply next_literal;[apply under;exact md|eapply and_right;apply here|].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|eapply and_left;apply here|apply eq_reflexivity|apply under;exact hs].
Qed.
Print Assumptions next.
