(** Bounded joint induction on the original ReadN/ReadA certificate. The
    model coordinates stay fixed even when a weak head step disappears. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticSuperdevelopmentBinder ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicVectorClock
 ArithmeticWorkerBodyParallelProgram ArithmeticDevelopedReadback ArithmeticSourceModelWitnesses
 ArithmeticParallelPassObservation ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticDevelopedReadbackInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDevelopedReadback.ArithmeticDevelopedReadback
 ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition test (p s:nat->term) b:=Imp (input p b (s 1)(s 2)(s 0)(s 3))
 (Imp (edge p (s 1)(s 2)(s 4))(result p b (s 1)(s 4)(s 0)(s 3))).
Definition template:=And (test (fun j=>Var(5+j))Var true)(test (fun j=>Var(5+j))Var false).
Local Abbreviation clock:=ArithmeticFusedSymbolicVectorClock.value.
Lemma calculate p s:clock 5 template p s=And (test p s true)(test p s false).
Proof.
 unfold clock,template,test,input,edge,ArithmeticNormalizedFacts.fact;cbn [subst_formula].
 rewrite !ArithmeticCheckerFacts.fact_subst,!ArithmeticSuperdevelopmentBinder.observed_subst,!result_sub;reflexivity.
Qed.
Lemma permitted:bounded template.
Proof. unfold template,test,input,edge,result,output,ArithmeticSuperdevelopmentBinder.observed;
 repeat first [apply bounded_and|apply bounded_imp|apply bounded_ex|apply bounded_or|
 apply ArithmeticNormalizedFacts.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition level p:=ArithmeticFusedSymbolicVectorClock.row 4 (bound p) template p.
Local Abbreviation pred p:=(ArithmeticFusedSymbolicVectorClock.predicate 4 (bound p) template p).
Definition previous p d:=before (pred p)d.
Lemma pred_ren p f:rename_formula(lift_rename f)(pred p)=pred(ren f p).
Proof. unfold ArithmeticFusedSymbolicVectorClock.predicate;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,ArithmeticFormulaActions.rename_shift;
 apply ArithmeticFusedSymbolicVectorClock.row_ext;intro j;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma prev_ren p d f:rename_formula f(previous p d)=previous (ren f p)(rn f d).
Proof. unfold previous;rewrite ArithmeticInductionSyntax.before_rename,pred_ren;reflexivity. Qed.
Definition field G p b n t d u i (read:derives G (input p b n t d u)):
 derives G (Le (nth i [n;t;d;u] Zero) (p 8)).
Proof. apply ArithmeticDiscreteOrder.reflects; exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ i read). Defined.
Definition size G p b n t d u y (read:derives G (input p b n t d u))(e:derives G (edge p n t y)):
 derives G (Le y (bound p)).
Proof.
 eapply or_elim;[exact e| |].
 - eapply left_equality;[apply here|apply under;eapply transitive;[exact (field _ _ _ _ _ _ _ 1 read)|apply ArithmeticAdditionCancellation.extend_right]].
 - eapply transitive;[exact (ArithmeticFusedSymbolicHeadStore.field_bound _ _ _ _ _ (here _ _))|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition use G p b n t d u y (r:derives G (level p d))(read:derives G (input p b n t d u))(e:derives G (edge p n t y)):
 derives G (result p b n y d u).
Proof.
 pose (v:=fun i=>nth i [d;n;t;u;y] Zero).
 assert (fit:forall i,i<5->derives G(Le(v i)(bound p))).
 { intros [|[|[|[|[|i]]]]] hi;cbn [v nth];try lia;
   first [exact (size _ _ _ _ _ _ _ _ read e)|eapply transitive;[first [exact (field _ _ _ _ _ _ _ 0 read)|exact (field _ _ _ _ _ _ _ 1 read)|exact (field _ _ _ _ _ _ _ 2 read)|exact (field _ _ _ _ _ _ _ 3 read)]|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof (ArithmeticFusedSymbolicVectorClock.use G 4 (bound p) template p d v r (eq_reflexivity G d)fit) as pair;rewrite calculate in pair.
 destruct b;[eapply and_left in pair|eapply and_right in pair]; exact (imp_elim _ _ _ (imp_elim _ _ _ pair read)e).
Defined.
Definition recurse G p b n t c u y d (ih:derives G (previous p d))(smaller:derives G (Le(Succ c)d))
 (read:derives G(input p b n t c u))(e:derives G(edge p n t y)):derives G(result p b n y c u).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G (pred p) d c ih smaller) as r.
 rewrite ArithmeticFusedSymbolicVectorClock.inst_row in r;exact (use _ _ _ _ _ _ _ _ r read e).
Defined.
Definition handlers:=forall G p b n t d u y,models G p->derives G(previous p d)->
 derives G(input p b n t d u)->derives G(edge p n t y)->derives G(result p b n y d u).
Definition derive (step:handlers) G p b n t d u y (M:models G p)
 (read:derives G (input p b n t d u))(e:derives G (edge p n t y)):derives G (result p b n y d u).
Proof.
 assert (rows:derives G(All(pred p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticFusedSymbolicVectorClock.bounded_row,permitted|].
   apply all_intro,imp_intro;match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);
   assert (ih:derives (F::K)(previous (ren S p)(Var 0))) by
    (replace (previous (ren S p)(Var 0)) with F;[apply here|unfold previous,past,ArithmeticInductionSyntax.insert;rewrite pred_ren;reflexivity]) end.
   apply ArithmeticFusedSymbolicVectorClock.intro;intros J f s mf fits at_d;rewrite calculate;apply and_intro;unfold test;apply imp_intro,imp_intro.
   all: match goal with |-derives ?K _=>assert (lifted:mv _ K f) by (intros T a;apply under,under,mf;exact a) end;
   eapply step;[exact (move_models _ _ _ _ lifted (move_models _ _ _ _ m M))|
     pose proof (lifted _ ih) as smaller;rewrite prev_ren in smaller;eapply ArithmeticPrefixRules.restrict;
       [exact smaller|eapply right_equality;[apply under,under;exact at_d|apply reflexive]]|
     apply under,here|apply here]. }
 pose proof (all_elim G _ d rows) as r;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in r;exact (use _ _ _ _ _ _ _ _ r read e).
Qed.
End ArithmeticDevelopedReadbackInduction.
Print Assumptions ArithmeticDevelopedReadbackInduction.derive.
