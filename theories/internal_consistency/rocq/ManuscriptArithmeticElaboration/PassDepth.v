(** Recover the numerical depth directly from an accepted original typing
    tree. Each of the six typing clauses checks its own coded depth. *)
From ManuscriptArithmeticElaboration Require Export SourceGrade.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Definition goal (e:nat->term) j:=Imp(Eq j(tj(e 2)(e 3)(e 4)(e 5)))(SourceGrade.value(e 0)(e 1)(e 2)).
Definition template:=goal(fun i=>Var(2+i))(Var 0).
Lemma at_row e c j:result template e c j=goal e j.
Proof. unfold result,template,goal;cbn[subst_formula];rewrite SourceGrade.value_sub;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,goal;apply bounded_imp;[constructor|apply bounded_ex,fact_bounded]. Qed.
Local Ltac other tag:=intros G e c cs _ _ _ _ _ _ _ _;rewrite at_row;apply imp_intro,false_elim;
 eapply(ArithmeticTreeDeductions.unary_distinct _ tag CVar);[discriminate|apply here].
Lemma cases:rule_cases template (Eq Zero Zero).
Proof.
 unfold rule_cases;cbn[ArithmeticCheckerRules.rules cases_for all_layouts fst snd].
 repeat split;try exact tt. 1,2:other GEmpty.
 1-6:intros G e c cs _ _ _ _ _ _ guards _;rewrite at_row;unfold goal;apply imp_intro;
 match goal with |-derives (?F::?J) _=>pose(h:=here J F) end;
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ h)as [depth rest];
 apply(SourceGrade.put _ _ _ _ (Var 2));eapply ArithmeticCheckerFacts.two_equal;
 [exact depth|apply eq_reflexivity|apply under;pose proof (and_left _ _ _ guards) as row;change (derives G (inst (invoke Natural[Var 0;Var 2]) (ArithmeticHornInstanceSyntax.predicate(e 1)(Succ(e 0))))) in row;rewrite ArithmeticHornInstanceSyntax.predicate_inst in row;exact row].
 all:other ERefl.
Qed.
Theorem from_tree G Q R c d D t A (raw:derives G(model Q R(Succ Q)))
 (tree:derives G(fact R(Succ Q)Tree[c;tj d D t A])):derives G(SourceGrade.value Q R d).
Proof.
 pose(e:=fun i=>nth i[Q;R;d;D;t;A]Zero).
 pose proof(ArithmeticSourceTreeInduction.tree G template (Eq Zero Zero)e c _ small cases
   (eq_reflexivity _ _) raw tree)as out;rewrite at_row in out.
 exact(imp_elim _ _ _ out (eq_reflexivity _ _)).
Qed.
Print Assumptions from_tree.
