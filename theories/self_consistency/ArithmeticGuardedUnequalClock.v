(** Compare independent physical histories by their two reverse indices.
    Each paired advance consumes a row from the left history. The bounded
    row quantifies over every remaining index of the right history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedZeroSelection ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFormulaActions.
Module ArithmeticGuardedUnequalClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dev:=ArithmeticWorkerBodyParallelProgram.pass.
Definition D (p:nat->term)i a:=digitF(p 3)(Succ(p 0))i a.
Definition E (p:nat->term)j b:=digitF(p 8)(Succ(p 5))j b.
Definition edge(p:nat->term)a b:=dev(p 11)(p 12)(p 10)a b.
Definition inputs (p:nat->term)i j a b:=And (Le i(p 2))(And (Le j(p 7))(And(D p i a)(And(E p j b)(edge p a b)))).
Definition answer(p:nat->term):=Eq(p 4)(p 9).
Definition test(p s:nat->term):=Imp(inputs p(s 0)(s 1)(s 2)(s 3))(answer p).
Definition template:=test(fun i=>Var(4+i))Var.
Definition box(p:nat->term):=Add (p 2)(Add(p 7)(p 11)).
Local Abbreviation vc:=ArithmeticFusedSymbolicVectorClock.value.
Lemma inputs_ren p i j a b f:rename_formula f(inputs p i j a b)=inputs (ren f p)(rn f i)(rn f j)(rn f a)(rn f b).
Proof. unfold inputs,D,E,edge;cbn [rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma value p s:vc 4 template p s=test p s.
Proof. unfold template,vc,test,inputs,D,E,edge,answer;cbn [subst_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. unfold template,test,inputs,D,E,edge,answer;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticBoundedDigits.digit_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition level p:=ArithmeticFusedSymbolicVectorClock.row 3 (box p) template p.
Definition use G p i j a b (l:derives G (level p i))(h:derives G (inputs p i j a b)):derives G (answer p).
Proof.
 pose (v:=fun k=>nth k [i;j;a;b] Zero).
 pose (hi:=and_left _ _ _ h);pose (hj:=and_left _ _ _ (and_right _ _ _ h)).
 pose (e:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))).
 assert (fit:forall k,k<4->derives G (Le(v k)(box p))).
 { intros [|[|[|[|k]]]] sm;unfold v,box;cbn [nth];try lia.
 - eapply transitive;[exact hi|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact hj|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 1 e)|eapply transitive with (t:=Add(p 7)(p 11));apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 2 e)|eapply transitive with (t:=Add(p 7)(p 11));apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticFusedSymbolicVectorClock.use G 3 _ template p i v l (eq_reflexivity _ _) fit) as pr;rewrite value in pr;exact (imp_elim _ _ _ pr h).
Qed.
Definition reindex G p i a j b u v (xy:derives G (Eq i a))(zw:derives G (Eq j b))(h:derives G (inputs p i j u v)):derives G (inputs p a b u v).
Proof. unfold inputs;pose (hd:=and_right _ _ _ (and_right _ _ _ h)).
 apply and_intro;[eapply left_equality;[exact xy|eapply and_left;exact h]|].
 apply and_intro;[eapply left_equality;[exact zw|eapply and_left;eapply and_right;exact h]|].
 apply and_intro;[exact (ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ xy (and_left _ _ _ hd))|].
 apply and_intro;[exact (ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ zw (and_left _ _ _ (and_right _ _ _ hd)))|exact (and_right _ _ _ (and_right _ _ _ hd))].
Qed.
Definition zero_case G p:=forall j a b,derives G (inputs p Zero j a b)->derives G (answer p).
Definition next_case G p i:=forall j a b,derives G (level p i)->derives G (inputs p (Succ i) j a b)->derives G (answer p).
Theorem run G p i j a b
 (z:forall J f,mv G J f->zero_case J (ren f p))
 (s:forall J f,mv G J f->forall k,next_case J (ren f p)k)
 (h:derives G (inputs p i j a b)):derives G (answer p).
Proof.
 assert (all:derives G (All(ArithmeticFusedSymbolicVectorClock.predicate 3(box p)template p))).
 { apply ArithmeticFusedSymbolicVectorClock.all;[apply bounded_template| |].
 - apply ArithmeticFusedSymbolicVectorClock.intro;intros J f v m fit eq0;rewrite value;apply imp_intro.
   eapply (z _ f);[intros F pf;apply under,m;exact pf|eapply reindex;[apply under;exact eq0|apply eq_reflexivity|apply here]].
 - intros J f k m ih;apply ArithmeticFusedSymbolicVectorClock.intro;intros K g v step fit eqk;rewrite value;apply imp_intro.
   pose proof (step _ ih) as row;rewrite ArithmeticFusedSymbolicVectorClock.row_ren in row.
   pose (fg:=fun i=>g(f i)).
   unfold answer,ren;rewrite !rename_term_comp;fold fg.
   match goal with |-derives ?A _=>assert (both:mv G A fg) by (intros F d;apply under;pose proof (step _ (m _ d)) as pr;rewrite ArithmeticDomainSyntax.rename_formula_comp in pr;exact pr) end.
   eapply (s _ fg both (rn g k)(v 1)(v 2)(v 3)).
   + apply under;unfold level;replace (box (ren fg p)) with (rn g(rn f(box p))) by (unfold box,ren,fg;cbn [rename_term];rewrite !rename_term_comp;reflexivity);erewrite ArithmeticFusedSymbolicVectorClock.row_ext;[exact row|intro ix;unfold fg,ren;rewrite rename_term_comp;reflexivity].
   + eapply reindex;[apply under;exact eqk|apply eq_reflexivity|];match goal with |-derives (?F::?K0) ?T=>replace T with F;[apply here|unfold inputs,D,E,edge,ren,fg;repeat rewrite rename_term_comp;reflexivity] end. }
 pose proof (all_elim G _ i all) as l;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in l;exact (use _ _ _ _ _ _ l h).
Qed.
End ArithmeticGuardedUnequalClock.
Print Assumptions ArithmeticGuardedUnequalClock.run.
