(** Bounded induction on the original applicative subject. At every
    smaller signed operator the source type, both labels and current
    subject may change. All four induction bounds come from the actual
    signed source or joined copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedSpineSyntax ArithmeticFusedOccurrenceCopySpineSource ArithmeticOccurrenceCopyDescent ArithmeticStampCopyProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineFoldSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation app_head:=ArithmeticFusedSelectedSpineSyntax.app_head.
Definition box(e:fs)i:=e(6+i).
Definition width X(e:fs):=Add(size X)(Add(e 6)(e 8)).
Definition goal A e t T l u a:=test A e Zero t T l u a.
Definition inputs X e t T l u a:=And(app_head t)(And(row X(e 0)(e 1)(e 2)t T l)(cp(box e)(e 3)(e 4)(e 5)t l u a)).
Definition point A X e t T l u a:=Imp(inputs X e t T l u a)(goal A e t T l u a).
Definition line A X e t:=alls 4(width X e)(point A(lift 4 X)(rr(fun i=>4+i)e)(up 4 t)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property A X e:=line A(ren S X)(rr S e)(Var 0).
Definition prior A X e t:=before(property A X e)t.
Lemma width_ren X e f:rn f(width X e)=width(ren f X)(rr f e).
Proof. unfold width;cbn [rename_term];rewrite ArithmeticFusedSelectedTypedMark.size_ren;reflexivity. Qed.
Lemma width_sub X e f:st f(width X e)=width(sub f X)(ss f e).
Proof. unfold width;cbn [subst_term];rewrite ArithmeticFusedOccurrenceCopySpineSource.size_sub;reflexivity. Qed.
Lemma inputs_ext X e z t T l u a(E:forall j,e j=z j):inputs X e t T l u a=inputs X z t T l u a.
Proof. unfold inputs,cp,box,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite E;reflexivity. Qed.
Lemma inputs_ren X e t T l u a f:rename_formula f(inputs X e t T l u a)=inputs(ren f X)(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedSelectedSpineSyntax.app_ren,ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Lemma inputs_sub X e t T l u a f:subst_formula f(inputs X e t T l u a)=inputs(sub f X)(ss f e)(st f t)(st f T)(st f l)(st f u)(st f a).
Proof. unfold inputs,cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;cbn [subst_formula];rewrite ArithmeticFusedSelectedSpineSyntax.app_sub,ArithmeticFusedSelectedTypedMark.row_sub,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;reflexivity. Qed.
Lemma point_ext A X e z t T l u a(E:forall j,e j=z j):point A X e t T l u a=point A X z t T l u a.
Proof. unfold point,goal;rewrite(inputs_ext X e z _ _ _ _ _ E),(ArithmeticRankedOccurrenceInduction.test_ext A e z _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren A X e t T l u a f:rename_formula f(point A X e t T l u a)=point A(ren f X)(rr f e)(rn f t)(rn f T)(rn f l)(rn f u)(rn f a).
Proof. unfold point,goal;cbn [rename_formula];rewrite inputs_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub A X e t T l u a f:subst_formula f(point A X e t T l u a)=point A(sub f X)(ss f e)(st f t)(st f T)(st f l)(st f u)(st f a).
Proof. unfold point,goal;cbn [subst_formula];rewrite inputs_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma line_ext A X e z t(E:forall j,e j=z j):line A X e t=line A X z t.
Proof. unfold line,width;rewrite(E 6),(E 8);f_equal;apply point_ext;intro i;unfold rr;rewrite E;reflexivity. Qed.
Lemma line_ren A X e t f:rename_formula f(line A X e t)=line A(ren f X)(rr f e)(rn f t).
Proof. unfold line;rewrite all_block_rename,point_ren,ren_lift,width_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma line_sub A X e t f:subst_formula f(line A X e t)=line A(sub f X)(ss f e)(st f t).
Proof. unfold line;rewrite block_subst,point_sub,sub_lift,width_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma prop_inst A X e t:inst t(property A X e)=line A X e t.
Proof. unfold inst,property;rewrite line_sub,sub_shift;apply line_ext;intro i;apply instantiate_shift_term. Qed.
Lemma prop_ren A X e f:rename_formula(lift_rename f)(property A X e)=property A(ren f X)(rr f e).
Proof. unfold property;rewrite line_ren,ren_shift;apply line_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren A X e t f:rename_formula f(prior A X e t)=prior A(ren f X)(rr f e)(rn f t).
Proof. unfold prior;rewrite before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq A X e:past(property A X e)=prior A(ren S X)(rr S e)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Definition rooms G X e t T l u a(H:derives G(inputs X e t T l u a)):forall i,i<4->derives G(Le(nth i[a;u;l;T]Zero)(width X e)).
Proof.
 pose(ty:=and_left _ _ _ (and_right _ _ _ H));pose(cop:=and_right _ _ _ (and_right _ _ _ H));pose(raw:=and_left _ _ _ cop);pose(mark:=and_right _ _ _ cop).
 intros[|[|[|[|i]]]] b.
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 4 mark)|eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]].
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 raw)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 4 ty)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 ty)|apply ArithmeticAdditionCancellation.extend_right].
 - lia.
Defined.
Definition use G A X e t T l u a(L:derives G(line A X e t))(I:derives G(inputs X e t T l u a)):derives G(goal A e t T l u a).
Proof. pose(s:=fun i=>nth i[a;u;l;T]Zero);pose proof(assigned 4 G(width X e)_ s (rooms _ _ _ _ _ _ _ _ I)L)as h.
 rewrite point_sub,assign_lift,assign_up,(point_ext A X _ e _ _ _ _ _ (fun j=>assign_up 4 s(e j)))in h;exact(imp_elim _ _ _ h I). Defined.
Definition old G A X e t f T l u a(L:derives G(prior A X e t))(B:derives G(Le(Succ f)t))(I:derives G(inputs X e f T l u a)):derives G(goal A e f T l u a).
Proof. pose proof(ArithmeticPrefixRules.use_row G _ t f L B)as h;rewrite prop_inst in h;exact(use _ _ _ _ _ _ _ _ _ h I). Defined.
Definition step G A X e:=forall K f,ext G K f->forall z,(forall i,z i=rn f(e i))->forall t T l u a,derives K(prior A(ren f X)z t)->derives K(inputs(ren f X)z t T l u a)->derives K(goal A z t T l u a).
Theorem all_rows G A X e(go:step G A X e):derives G(All(property A X e)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply alls_bounded;unfold point,inputs,goal,cp,app_head;apply bounded_imp;[apply bounded_and;[apply exists_bounded,bounded_eq|apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded]]|apply ArithmeticRankedOccurrenceInduction.test_bounded]|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(f:=fun i=>4+S i);set(q:=rr(fun i=>4+i)(rr S e)).
 match goal with |-derives ?K _=>assert(m:ext G K f)end.
 { intros V h;apply under;pose proof(renaming _ _ S h)as r;pose proof(push 4(width(ren S X)(rr S e))_ _(under _(past(property A X e))_ r))as rr0;unfold raise in rr0;rewrite ArithmeticDomainSyntax.rename_formula_comp in rr0;exact rr0. }
 assert(E:lift 4(ren S X)=ren f X)by(unfold lift,f;rewrite ren_comp;reflexivity).
 match goal with |-derives ?K _=>change(derives K(goal A q(up 4(Var 0))(Var 3)(Var 2)(Var 1)(Var 0)))end.
 eapply(go _ f m q);[intro i;exact(rename_term_comp (e i)(fun i=>4+i) S)| |].
 - rewrite <-E;apply under;pose proof(push 4(width(ren S X)(rr S e))_ _(here(map shift_formula G)(past(property A X e))))as h;unfold raise in h.
   rewrite past_eq,prior_ren in h;rewrite past_eq;exact h.
 - rewrite <-E;apply here.
Qed.
Theorem run G A X e t T l u a(go:step G A X e)(I:derives G(inputs X e t T l u a)):derives G(goal A e t T l u a).
Proof. pose proof(all_elim G _ t(all_rows G A X e go))as h;rewrite prop_inst in h;exact(use _ _ _ _ _ _ _ _ _ h I). Qed.
End ArithmeticFusedOccurrenceCopySpineFoldSyntax.
Print Assumptions ArithmeticFusedOccurrenceCopySpineFoldSyntax.run.
