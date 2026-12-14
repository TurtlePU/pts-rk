(** Bounded source-code induction, specialized to an operation with two
    marked endpoints and a context or cutoff. Its previous rows are
    available at arbitrary changed markings and operation parameters. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyVariableSpine
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition rel A p c t l u a:=test A p c t l u a Zero.
Definition inp A(p:fs)c t l u a:=And(row(p 0)(p 1)t)(rel A p c t l u a).
Definition point A(p:fs)c t l u a:=Imp(inp A p c t l u a)(row(p 0)(p 1)u).
Definition at_code A p t:=alls 4(p 0)(point A(ren(fun i=>4+i)p)(Var 3)(up 4 t)(Var 2)(Var 1)(Var 0)).
Definition property A p:=at_code A(ren S p)(Var 0).
Definition prior A p t:=before(property A p)t.
Definition rr G D c l u a:=forall i,i<4->derives G(Le(nth i[a;u;l;c]Zero)D).
Lemma point_ext A p q c t l u a(E:forall i,p i=q i):point A p c t l u a=point A q c t l u a.
Proof. unfold point,inp,rel;rewrite(E 0),(E 1),(ArithmeticRankedOccurrenceInduction.test_ext A p q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren A p c t l u a f:rename_formula f(point A p c t l u a)=point A(ren f p)(rn f c)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold point,inp,rel;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyVariableSpine.row_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub A p c t l u a f:subst_formula f(point A p c t l u a)=point A(sub f p)(st f c)(st f t)(st f l)(st f u)(st f a).
Proof. unfold point,inp,rel;cbn [subst_formula];rewrite !ArithmeticFusedOccurrenceCopyVariableSpine.row_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma at_bounded A p t:bounded(at_code A p t).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and|];first[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]. Qed.
Lemma at_ext A p q t(E:forall i,p i=q i):at_code A p t=at_code A q t.
Proof. unfold at_code;rewrite(E 0);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma at_ren A p t f:rename_formula f(at_code A p t)=at_code A(ren f p)(rn f t).
Proof. unfold at_code;rewrite all_block_rename,point_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma at_sub A p t f:subst_formula f(at_code A p t)=at_code A(sub f p)(st f t).
Proof. unfold at_code;rewrite block_subst,point_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst A p t:inst t(property A p)=at_code A p t.
Proof. unfold property,inst;rewrite at_sub;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren A p f:rename_formula(lift_rename f)(property A p)=property A(ren f p).
Proof. unfold property;rewrite at_ren;apply at_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren A p t f:rename_formula f(prior A p t)=prior A(ren f p)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma past_property A p:past(property A p)=prior A(ren S p)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Definition use_at G A p t c l u a (H:derives G(at_code A p t))(B:rr G(p 0)c l u a)(T:derives G(row(p 0)(p 1)t))(O:derives G(rel A p c t l u a)):derives G(row(p 0)(p 1)u).
Proof. pose(s:=fun i=>nth i[a;u;l;c]Zero);pose proof(assigned 4 G(p 0)_ s B H)as rule;rewrite point_sub,assign_up,(point_ext A _ p _ _ _ _ _ (fun i=>assign_up 4 s(p i)))in rule;exact(imp_elim _ _ _ rule(and_intro _ _ _ T O)). Defined.
Definition child G A p t c f l u a (H:derives G(prior A p t))(LT:derives G(Le(Succ f)t))(B:rr G(p 0)c l u a)(T:derives G(row(p 0)(p 1)f))(O:derives G(rel A p c f l u a)):derives G(row(p 0)(p 1)u).
Proof. pose proof(ArithmeticPrefixRules.use_row G _ t f H LT)as line;rewrite property_inst in line;exact(use_at G A p f c l u a line B T O). Defined.
Definition step G A p:=forall K f,ext G K f->forall q,(forall i,q i=rn f(p i))->forall c t l u a,
 rr K(q 0)c l u a->derives K(prior A q t)->derives K(inp A q c t l u a)->derives K(row(q 0)(q 1)u).
Theorem all_rows G A p(go:step G A p):derives G(All(property A p)).
Proof.
 apply course_of_values;[apply at_bounded|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(q:=ren(fun i=>4+i)(ren S p)).
 match goal with |-derives ?C _=>assert(m:ext G C(fun i=>4+S i))end.
 { intros X h;apply under;pose proof(renaming _ _ S h)as r;pose proof(push 4(shift_term(p 0))_ _(under _(past(property A p))_ r))as rr0;unfold raise in rr0;rewrite ArithmeticDomainSyntax.rename_formula_comp in rr0;exact rr0. }
 eapply(go _ _ m q);[intros i;unfold q,ren;rewrite rename_term_comp;reflexivity| | |apply here].
 - intros i b;do 4(destruct i as[|i];[apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|]);lia.
 - pose proof(push 4(shift_term(p 0))_ _(here(map shift_formula G)(past(property A p))))as h;unfold raise in h;apply under.
   match goal with |-derives ?K _=>change(derives K(prior A(ren(fun i=>4+i)(ren S p))(rn(fun i=>4+i)(Var 0))))end.
   rewrite <-prior_ren,<-past_property;exact h.
Qed.
Theorem run G A p c t l u a(go:step G A p)(B:rr G(p 0)c l u a)(T:derives G(row(p 0)(p 1)t))(O:derives G(rel A p c t l u a)):derives G(row(p 0)(p 1)u).
Proof. pose proof(all_elim G _ t(all_rows G A p go))as line;rewrite property_inst in line;exact(use_at _ _ _ _ _ _ _ _ line B T O). Qed.
End ArithmeticFusedOccurrenceCopySpineInduction.
Print Assumptions ArithmeticFusedOccurrenceCopySpineInduction.run.
