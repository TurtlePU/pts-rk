(** Recover the numerical value of the universe code in a physical original
    formation. Variable and application results obtain scope by preservation
    for the literal lookup and substitution; conversion supplies scope itself. *)
From SourceInduction Require Export PacketRows.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticReadbackSortGrade ArithmeticDigitSubstitution ArithmeticStructuralCallBounds ArithmeticScopeCarrier ArithmeticNumeralDeductions ArithmeticLookupScope ArithmeticHornProofs
 ArithmeticSubstitutionScope ArithmeticNumericConstructors ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation U := (unary TSort).
Local Abbreviation num W S g v := (fact S (Succ W) Natural [g;v]).
Definition value W S g:=BEx W (num (shift_term W)(shift_term S)(shift_term g)(Var 0)).
Lemma value_sub W S g a:subst_formula a(value W S g)=value (subst_term a W)(subst_term a S)(subst_term a g).
Proof. unfold value,BEx;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma put G W S g v (h:derives G(num W S g v)):derives G(value W S g).
Proof. apply (ex_intro _ _ v);unfold inst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !instantiate_shift_term.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 h)|exact h]. Qed.
Lemma scoped G W S n g (m:derives G(model W S(Succ W)))(sc:derives G(fact S(Succ W) Scope[n;U g])):
 derives G(value W S g).
Proof. exact (ArithmeticReadbackSortGrade.scoped G
 (ArithmeticHereditaryNormalSetup.HereditaryNormalParameters W Zero Zero Zero S Zero Zero Zero) n g m sc). Qed.
Definition goal (e:nat->term) j:=Imp (Eq j (tj(e 4)(e 5)(e 6)(U(e 7)))) (value(e 2)(e 3)(e 7)).
Definition template:=goal (fun n=>Var(2+n))(Var 0).
Lemma exact_goal e c j:result template e c j=goal e j.
Proof. unfold result,template,goal;cbn [subst_formula];rewrite value_sub;reflexivity. Qed.
Definition tables (e:nat->term):=And (model(e 2)(e 3)(Succ(e 2))) (Le(ArithmeticScopeCarrier.scope_limit(e 0))(e 2)).
Lemma tables_sub e s:subst_formula s(tables e)=tables(fun i=>subst_term s(e i)).
Proof. unfold tables;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,goal,value;apply bounded_imp;[constructor|apply bounded_ex,fact_bounded]. Qed.
Local Ltac guard_row H := first [exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in guard_row t].
Local Ltac begin_case := intros G e c cs A M _ _ _ _ guards _;rewrite exact_goal;unfold goal;apply imp_intro;
 unfold assumptions in A;rewrite tables_sub in A;change (derives G(tables e)) in A;
 match goal with |-derives (?E::?J) _=>
 pose (sm:=under G E _ M:derives(E::G)(model(e 0)(e 1)(Succ(e 0))));
 pose (dm:=under G E _ (and_left _ _ _ A));
 pose (room:=under G E _ (and_right _ _ _ A)) end;
 cbn [ArithmeticCheckerRules.rule_sort ArithmeticCheckerRules.rule_variable ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_application ArithmeticCheckerRules.rule_conversion
 ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in guards;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards;
 match goal with |-derives (?E::?J) _=>pose (fields:=here J E) end.
Local Ltac decoded evidence := destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ evidence) as [_ [_ [_ last]]].
Local Ltac raw H := apply under;guard_row H.
Local Ltac non_type := intros G e c cs A M _ _ _ _ _ _;rewrite exact_goal;unfold goal;apply imp_intro,false_elim;
 first [eapply (ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|apply here]|eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|apply here]].
Lemma cases:rule_cases template (tables Var).
Proof.
 unfold rule_cases;cbn [ArithmeticCheckerRules.rules cases_for all_layouts fst snd].
 repeat split;try exact tt.
 1,2:non_type.
 - begin_case;decoded fields.
   apply (put _ _ _ _ Zero);eapply ArithmeticCheckerFacts.two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact last|apply eq_reflexivity|].
   eapply ArithmeticNumericConstructors.zero;[exact dm|].
   eapply transitive;[|exact room]. unfold ArithmeticScopeCarrier.scope_limit.
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;cbn;lia|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive].
 - begin_case;decoded fields. eapply scoped;[exact dm|].
   eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact last|].
   eapply ArithmeticLookupScope.scope_lookup;[exact room|exact sm|exact dm|raw guards|raw guards].
 - begin_case;decoded fields. eapply put. eapply ArithmeticCheckerFacts.two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact last|apply eq_reflexivity|].
   eapply ArithmeticScopeCarrier.lift_fact;[exact room|exact sm|exact dm|raw guards].
 - begin_case;decoded fields. apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ TPi TSort);[discriminate|exact last].
 - begin_case;decoded fields. eapply scoped;[exact dm|].
   eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact last|].
   eapply ArithmeticSubstitutionScope.scope_substitute;[exact room|exact sm|exact dm|apply zero|raw guards| |raw guards].
   eapply ArithmeticScopeCarrier.lift_fact;[exact room|exact sm|exact dm|raw guards].
 - begin_case;decoded fields. eapply scoped;[exact dm|].
   eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact last|].
   eapply ArithmeticScopeCarrier.lift_fact;[exact room|exact sm|exact dm|raw guards].
 - non_type.
 - non_type.
 - non_type.
 - non_type.
 - non_type.
 - non_type.
 - non_type.
 - non_type.

Qed.
Theorem from_formation G Q R W S c d D t g (m:derives G(model Q R(Succ Q)))(dm:derives G(model W S(Succ W)))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit Q) W))
 (formed:derives G(fact R(Succ Q) Tree[c;tj d D t(U g)])):derives G(value W S g).
Proof.
 pose (e:=fun i=>nth i [Q;R;W;S;d;D;t;g] Zero).
 assert (a:assumptions G (tables Var) e) by (unfold assumptions;rewrite tables_sub;apply and_intro;assumption).
 pose proof (ArithmeticSourceTreeInduction.tree _ template _ e c _ small cases a m formed) as h.
 rewrite exact_goal in h;exact(imp_elim _ _ _ h (eq_reflexivity _ _)).
Qed.
Print Assumptions from_formation.
