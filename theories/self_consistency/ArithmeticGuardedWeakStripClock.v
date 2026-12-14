(** Bounded induction on the original weak certificate. The common
    observer is fixed as the recursion descends the function spine. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticWorkerBodyParallelProgram ArithmeticWeakTargetModelRecovery ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadResidual
 ArithmeticFusedSymbolicVectorClock ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedFacts ArithmeticGuardedHeadStorePath.
Module ArithmeticGuardedWeakStripClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation wk:=ArithmeticWeakTargetModelRecovery.weak. Local Abbreviation dev:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation result:=ArithmeticFusedSymbolicHeadResidual.result. Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready.
Definition inputs (p:nat->term) n t c u x:=And (Le(Add n t)(p 6))(And (Le(Add n u)(p 6))(And (Le c(p 6))(And (wk(p 7)(p 8)n t c u)(dev p n t x)))).
Definition test (p s:nat->term):=Imp (inputs p (s 1)(s 2)(s 0)(s 3)(s 4))(result p (s 1)(s 0)(s 3)(s 4)).
Definition template:=test (fun i=>Var(5+i))Var.
Definition box(p:nat->term):=Add(p 6)(p 0).
Local Abbreviation vc:=ArithmeticFusedSymbolicVectorClock.value.
Lemma inputs_ren p n t c u x f:rename_formula f(inputs p n t c u x)=inputs (ren f p)(rn f n)(rn f t)(rn f c)(rn f u)(rn f x).
Proof. unfold inputs,dev;cbn [rename_formula rename_term];rewrite ArithmeticWeakTargetModelRecovery.weak_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma value p s:vc 5 template p s=test p s.
Proof. unfold template,vc,test,inputs,dev;cbn [subst_formula subst_term];rewrite ArithmeticWeakTargetModelRecovery.weak_subst,ArithmeticWorkerBodyParallelProgram.pass_subst,ArithmeticFusedSymbolicHeadResidual.result_sub;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. unfold template,test,inputs,dev,wk;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticFusedSymbolicHeadResidual.bounded_result|apply ArithmeticNormalizedFacts.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition level p:=ArithmeticFusedSymbolicVectorClock.row 4 (box p) template p.
Local Abbreviation pred p:=(ArithmeticFusedSymbolicVectorClock.predicate 4 (box p) template p).
Definition previous p c:=before (pred p)c.
Lemma pred_ren p f:rename_formula(lift_rename f)(pred p)=pred(ren f p).
Proof. unfold ArithmeticFusedSymbolicVectorClock.predicate;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,ArithmeticFormulaActions.rename_shift;
 apply ArithmeticFusedSymbolicVectorClock.row_ext;intro j;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma prev_ren p c f:rename_formula f(previous p c)=previous (ren f p)(rn f c).
Proof. unfold previous;rewrite before_rename,pred_ren;reflexivity. Qed.
Definition row_use G p n t c u x (all:derives G (level p c))(i:derives G (inputs p n t c u x)):derives G (result p n c u x).
Proof.
 pose (v:=fun j=>nth j [c;n;t;u;x] Zero).
 pose (bt:=and_left _ _ _ i);pose (bu:=and_left _ _ _ (and_right _ _ _ i));pose (bc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ i))).
 pose (e:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ i)))).
 assert (fit:forall j,j<5->derives G (Le(v j)(box p))).
 { intros [|[|[|[|[|j]]]]] h;unfold v,box;cbn [nth];try lia;
   try (eapply transitive;[first [exact bc|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bt]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|first [exact bt|exact bu]]]|apply ArithmeticAdditionCancellation.extend_right]).
   eapply transitive;[exact (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ e)|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticFusedSymbolicVectorClock.use G 4 _ template p c v all (eq_reflexivity _ _) fit) as a;rewrite value in a;exact (imp_elim _ _ _ a i).
Qed.
Definition descend G p n t c u x a (ih:derives G (previous p a))(lt:derives G (Le(Succ c)a))(h:derives G (inputs p n t c u x)):derives G (result p n c u x).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ a c ih lt) as r;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in r;exact (row_use _ _ _ _ _ _ _ r h). Qed.
Definition tables(p:nat->term):=And (ArithmeticCheckerFacts.model(p 9)(p 10)(Succ(p 9)))
 (And (ArithmeticNormalizedFacts.model(p 7)(p 10)(Succ(p 9))(p 8)(Succ(p 7)))(ready(p 6)p)).
Lemma tables_ren p f:rename_formula f(tables p)=tables(ren f p).
Proof. unfold tables;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticFusedSymbolicHeadStore.ready_ren;reflexivity. Qed.
Definition local:=forall G p n t c u x,derives G (tables p)->derives G (previous p c)->derives G (inputs p n t c u x)->derives G (result p n c u x).
Definition derive (one:local) G p n t c u x (m:derives G (tables p))(i:derives G (inputs p n t c u x)):derives G (result p n c u x).
Proof.
 assert (all:derives G (All(pred p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_template|].
   apply all_intro,imp_intro;match goal with |-derives (?F::?K) _=>pose (e:=ArithmeticSourceModelWitnesses.under_binder G F);assert (ih:derives (F::K)(previous (ren S p)(Var 0))) by (replace (previous (ren S p)(Var 0)) with F;[apply here|unfold previous,past,ArithmeticInductionSyntax.insert;rewrite pred_ren;reflexivity]) end.
   apply ArithmeticFusedSymbolicVectorClock.intro;intros J g v more fit clock;rewrite value;apply imp_intro.
   match type of more with mv ?K _ g=>match goal with |-derives ?D _=>assert (l:mv K D g) by (intros F d;apply under,more;exact d) end end.
   pose proof (l _ ih) as k;rewrite prev_ren in k. eapply one;[rewrite <-tables_ren,<-tables_ren;apply l,e;exact m| |apply here].
   eapply ArithmeticPrefixRules.restrict;[exact k|eapply right_equality;[apply under;exact clock|apply reflexive]]. }
 pose proof (all_elim G _ c all) as a;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in a;exact (row_use _ _ _ _ _ _ _ a i).
Qed.
Definition slots (p:nat->term) B W R N T (j:nat):=nth j [p 0;p 1;p 2;p 3;p 4;p 5;B;N;T;W;R] Zero.
Theorem single (one:local):ArithmeticGuardedHeadStorePath.single.
Proof. intros G B W R N T p n t c u x r norm m bt bu bc w d.
 eapply (derive one G (slots p B W R N T)n t c u x);[apply and_intro;[exact r|apply and_intro;assumption]|].
 unfold inputs;repeat first [exact bt|exact bu|exact bc|exact w|exact d|apply and_intro].
Qed.
End ArithmeticGuardedWeakStripClock.
Print Assumptions ArithmeticGuardedWeakStripClock.single.
