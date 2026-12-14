(** Locate the genuine variable declaration at the head of any signed
    original application. The induction follows the exact operator
    row selected in the same source chart. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineStart
 ArithmeticFusedSelectedSpineTotal ArithmeticFusedSelectedSpineLeaf ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticSourceModelWitnesses ArithmeticRankedOccurrenceInduction.
Module ArithmeticFusedOccurrenceCopySpineSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation app_head:=ArithmeticFusedSelectedSpineSyntax.app_head. Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation found:=ArithmeticFusedOccurrenceCopySpineDeclaration.found.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Definition point X Z n D t T l:=row X Z n D t T l.
Definition stored X Z n D t:=exists_block 2(size X)(point(lift 2 X)(up 2 Z)(up 2 n)(up 2 D)(up 2 t)(Var 1)(Var 0)).
Definition input X Z n D B t:=And(Le t B)(And(app_head t)(stored X Z n D t)).
Definition line X Z n D B t:=Imp(input X Z n D B t)(found X n D B t).
Definition property X Z n D B:=line(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term B)(Var 0).
Definition prior X Z n D B t:=before(property X Z n D B)t.
Lemma size_sub X f:st f(size X)=size(sub f X).
Proof. unfold size;rewrite ArithmeticFusedSelectedTypedMark.key_sub;reflexivity. Qed.
Lemma stored_ren X Z n D t f:rename_formula f(stored X Z n D t)=stored(ren f X)(rn f Z)(rn f n)(rn f D)(rn f t).
Proof. unfold stored,point;rewrite block_rename,ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticFusedSelectedTypedMark.size_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma stored_sub X Z n D t f:subst_formula f(stored X Z n D t)=stored(sub f X)(st f Z)(st f n)(st f D)(st f t).
Proof. unfold stored,point;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedSelectedTypedMark.row_sub,size_sub,sub_lift,!lifted_up;reflexivity. Qed.
Lemma line_ren X Z n D B t f:rename_formula f(line X Z n D B t)=line(ren f X)(rn f Z)(rn f n)(rn f D)(rn f B)(rn f t).
Proof. unfold line,input;cbn [rename_formula];rewrite ArithmeticFusedSelectedSpineSyntax.app_ren,stored_ren,ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren;reflexivity. Qed.
Lemma line_sub X Z n D B t f:subst_formula f(line X Z n D B t)=line(sub f X)(st f Z)(st f n)(st f D)(st f B)(st f t).
Proof. unfold line,input;cbn [subst_formula];rewrite ArithmeticFusedSelectedSpineSyntax.app_sub,stored_sub,ArithmeticFusedOccurrenceCopySpineDeclaration.found_sub;reflexivity. Qed.
Lemma prop_inst X Z n D B t:inst t(property X Z n D B)=line X Z n D B t.
Proof. unfold inst,property;rewrite line_sub,sub_shift,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren X Z n D B f:rename_formula(lift_rename f)(property X Z n D B)=property(ren f X)(rn f Z)(rn f n)(rn f D)(rn f B).
Proof. unfold property;rewrite line_ren,ren_shift,!rename_shift;reflexivity. Qed.
Lemma prior_ren X Z n D B t f:rename_formula f(prior X Z n D B t)=prior(ren f X)(rn f Z)(rn f n)(rn f D)(rn f B)(rn f t).
Proof. unfold prior;rewrite before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq X Z n D B:past(property X Z n D B)=prior(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term B)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Definition store G X Z n D t T l(R:derives G(row X Z n D t T l)):derives G(stored X Z n D t).
Proof. pose(s:=fun i=>nth i[l;T]Zero);eapply(ArithmeticWitnessAssignments.witnesses G 2(size X)_ s).
 - intros[|[|i]] b;[eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 4 R)|eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 R)|lia].
 - unfold point;rewrite ArithmeticFusedSelectedTypedMark.row_sub,assign_lift,!assign_up;exact R.
Defined.
Definition use G X Z n D B t T l(P:derives G(line X Z n D B t))(S:derives G(Le t B))(A:derives G(app_head t))(R:derives G(row X Z n D t T l)):derives G(found X n D B t).
Proof. exact(imp_elim _ _ _ P(and_intro _ _ _ S(and_intro _ _ _ A(store _ _ _ _ _ _ _ _ R)))). Defined.
Definition old G X Z n D B t f T l(P:derives G(prior X Z n D B t))(less:derives G(Le(Succ f)t))(room:derives G(Le f B))(app0:derives G(app_head f))(R:derives G(row X Z n D f T l)):derives G(found X n D B f).
Proof. pose proof(ArithmeticPrefixRules.use_row G _ t f P less)as h;rewrite prop_inst in h;exact(use _ _ _ _ _ _ _ _ _ h room app0 R). Defined.
Definition at_node_checked G X Z n D B t f x T l(M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S:derives G(table X Z))(P:derives G(prior X Z n D B t))(B0:derives G(Le t B))(e:derives G(Eq t(app f x)))(row0:derives G(row X Z n D(app f x)T l)):derives G(found X n D B t).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.application;[exact S|exact row0|];intros J g o mv eq orig0 left right;rewrite ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren.
 pose proof(mv _ e)as same;cbn [rename_formula]in same;rewrite ArithmeticBinaryConstructors.binary_rename in same.
 pose(less:=right_equality J _ _ _ (symmetry _ _ _ same)(ArithmeticBinaryConstructors.first_bound J TApp(rn g f)(rn g x))).
 pose(b:=mv _ B0);pose(a:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ less)b).
 pose proof(mv _ M)as m;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in m;pose proof(mv _ P)as p;rewrite prior_ren in p.
 eapply ArithmeticFusedOccurrenceCopySpineDeclaration.change;[apply symmetry;exact same|eapply ArithmeticFusedOccurrenceCopySpineDeclaration.append;[eapply left_equality;[exact same|exact b]|]].
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app_checked J(ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)o m orig0)|eapply ArithmeticFusedOccurrenceCopySpineDeclaration.at_variable;[apply here|apply under;exact a]|].
 eapply old;[apply under;exact p|apply under;exact less|apply under;exact a|apply here|apply under;exact left].
Defined.
Definition at_node G X Z n D B t f x T l(M:derives G(ready X))(S:derives G(table X Z))(P:derives G(prior X Z n D B t))(B0:derives G(Le t B))(e:derives G(Eq t(app f x)))(row0:derives G(row X Z n D(app f x)T l)):derives G(found X n D B t).
Proof. exact(at_node_checked G X Z n D B t f x T l (and_left _ _ _ M) S P B0 e row0). Qed.
Theorem rows_checked G X Z n D B(M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S0:derives G(table X Z)):derives G(All(property X Z n D B)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[unfold property,line,input,stored,app_head,point;apply bounded_imp;[apply bounded_and;[apply bounded_le|apply bounded_and;[apply exists_bounded,bounded_eq|apply exists_bounded,ArithmeticCheckerFacts.fact_bounded]]|apply ArithmeticFusedOccurrenceCopySpineDeclaration.found_bounded]|].
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives (?I::?P::?J) _=>set(K:=I::P::J);pose(h:=here(P::J)I);pose(p:=under(P::J)I P(here J P));pose(mv:=fun A(v:derives G A)=>under _ I _(under _ P _(renaming G A S v)))end.
 assert(p0:derives K(prior(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term B)(Var 0)))by(rewrite <-past_eq;exact p);pose proof(mv _ M)as mm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in mm;pose proof(mv _ S0)as ss;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in ss.
 eapply(ArithmeticFusedSelectedSpineTotal.open_app K(Var 0));[eapply and_left;eapply and_right;exact h|].
 intros J0 g f x mv2 eq;rewrite ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren;pose proof(mv2 _ ss)as tb;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tb.
 pose proof(mv2 _ mm)as ok;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in ok;pose proof(mv2 _ p0)as pr;rewrite prior_ren in pr.
 pose proof(mv2 _ (and_right _ _ _ (and_right _ _ _ h)))as st;rewrite stored_ren in st;pose(b:=mv2 _ (and_left _ _ _ h)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact st];unfold raise;rewrite ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren.
 match goal with |-derives (?A::?J1) _=>set(K1:=A::J1);pose(r0:=here J1 A);pose(move:=ArithmeticSourceModelWitnesses.under_block 2 J0 (size(ren g(ren S X))) A)end.
 pose proof(move _ eq)as e;cbn [rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof(move _ tb)as tb0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tb0;pose proof(move _ ok)as ok0;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in ok0.
 pose proof(move _ pr)as pr0;rewrite prior_ren in pr0;eapply at_node_checked;[exact ok0|exact tb0|exact pr0|exact(move _ b)|exact e|].
 eapply ArithmeticFactTransport.transport;[|exact r0];repeat first[split|apply eq_reflexivity|exact e|exact tt].
Qed.
Theorem rows G X Z n D B(M:derives G(ready X))(S0:derives G(table X Z)):derives G(All(property X Z n D B)).
Proof. exact(rows_checked G X Z n D B (and_left _ _ _ M) S0). Qed.
Theorem application_checked G X Z n D B f x T l(M:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(S:derives G(table X Z))(B0:derives G(Le(app f x)B))(R:derives G(row X Z n D(app f x)T l)):derives G(found X n D B(app f x)).
Proof. pose proof(all_elim G _ (app f x)(rows_checked G X Z n D B M S))as h;rewrite prop_inst in h;exact(use _ _ _ _ _ _ _ _ _ h B0 (ArithmeticFusedSelectedSpineStart.present G f x)R). Qed.
Theorem application G X Z n D B f x T l(M:derives G(ready X))(S:derives G(table X Z))(B0:derives G(Le(app f x)B))(R:derives G(row X Z n D(app f x)T l)):derives G(found X n D B(app f x)).
Proof. exact(application_checked G X Z n D B f x T l (and_left _ _ _ M) S B0 R). Qed.
End ArithmeticFusedOccurrenceCopySpineSource.
Print Assumptions ArithmeticFusedOccurrenceCopySpineSource.application.
