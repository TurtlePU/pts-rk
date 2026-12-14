(** A literal structural count fits logarithmically in its input code.
    The two factors in a binary node are paid by the original pair square. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticScopeConstructors ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors
 ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticPairDeductions ArithmeticNumeralDeductions ArithmeticNumeralExponent.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation node := ArithmeticTermNodesProgram.fact.
Local Abbreviation count_model := ArithmeticTermNodesProgram.model.
Local Abbreviation rn := rename_term.
Local Abbreviation env := (nat->term).
Local Abbreviation extl := ArithmeticAdditionCancellation.extend_right.
Local Abbreviation extr := ArithmeticDigitBounds.extend_left.
Lemma binary_mass G tag a b i j (A:derives G(Le(Exp i)a))(B:derives G(Le(Exp j)b)):
 derives G(Le(Exp(Succ(Add i j)))(binary tag a b)).
Proof.
 pose(ab:=ArithmeticProductComparison.monotone _ _ _ _ _ A B).
 pose(first:=transitive _ _ _ _ ab(ArithmeticProductComparison.left_monotone _ _ _ b (extl G a b))).
 pose(second:=transitive _ _ _ _ ab(ArithmeticProductComparison.monotone _ _ _ _ _ (reflexive G a)(extr G a b))).
 eapply left_equality;[apply symmetry,arithmetic,exponent_successor|].
 eapply left_equality;[apply addition;apply symmetry,ArithmeticExponentLaws.sum|].
 eapply transitive with(t:=Add(Mul(Add a b)a)(Mul(Add a b)b)).
 - apply ArithmeticAdditionOrder.monotone;[eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|exact second]|exact first].
 - eapply transitive with(t:=Mul(Add a b)(Add a b)).
   + eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|apply reflexive].
   + eapply transitive with(t:=pair_term a b);[eapply transitive;[apply extr|apply extl]|].
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Definition point (e:env) t i:=Imp(node(e 0)(e 1)t i)(Le(Exp i)t).
Definition schema (_:bool):=point(fun j=>Var(2+j))(Var 1)(Var 0).
Lemma exact_fields e tag t v:BoundedWalk.instance 1 schema tag e t v=point e t(v 0).
Proof. unfold BoundedWalk.instance,schema,point;cbn [subst_formula];rewrite ArithmeticTermNodesProgram.fact_subst;reflexivity. Qed.
Definition past:=BoundedWalk.past(BoundedWalk.both 1 schema).
Lemma child G e t a i (I:derives G(past e t))(lt:derives G(Le(Succ a)t))(row:derives G(node(e 0)(e 1)a i)):
 derives G(Le(Exp i)a).
Proof.
 pose(v:=fun _:nat=>i).
 assert(price:forall j,j<1->derives G(Le(v j)(e 0)))by(intros;exact(Workspace.field _ _ _ _ _ 1 row)).
 pose proof(BoundedWalk.child _ 1 schema true e t a v I lt price)as h;rewrite exact_fields in h;exact(imp_elim _ _ _ h row).
Qed.
Lemma leaf G V H t i variable:branch(ArithmeticTermNodesProgram.leaf_rule variable)G V Zero Zero H(Succ V)
 (ArithmeticTermNodesProgram.query t i)(Le(Exp i)t).
Proof.
 unfold branch;rewrite ArithmeticTermNodesViews.leaf_size;unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula rename_term].
 match goal with |-derives ?J _=>pose(args:=ArithmeticRelativeHornArguments.argument J (ArithmeticTermNodesProgram.leaf_rule variable)
 Zero Zero H(Succ V)Context[unary(ArithmeticScopeConstructors.leaf_tag variable)(Var 0);Succ Zero][t;i]);
 pose proof(args 0 eq_refl (here _ _))as T;pose proof(args 1 eq_refl (here _ _))as I end.
 rewrite ArithmeticTermNodesViews.leaf_size in T,I;cbn [nth] in T,I.
 eapply right_equality;[exact T|]. eapply left_equality;[apply exponential;exact I|].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
 eapply left_equality;[apply symmetry;exact(ArithmeticNumeralExponent.power 1 _)|exact(ArithmeticNumeralDeductions.order 32 2 ltac:(lia) _)].
Qed.
Lemma binary_case G e t i q (P:derives G(past e t)):branch(ArithmeticTermNodesProgram.node_rule q)G(e 0)Zero Zero(e 1)(Succ(e 0))
 (ArithmeticTermNodesProgram.query t i)(Le(Exp i)t).
Proof.
 unfold branch;rewrite ArithmeticTermNodesViews.node_size;unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula rename_term].
 match goal with |-derives (?M::?J) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_block 4 G(e 0) M);
 pose(args:=ArithmeticRelativeHornArguments.argument (M::J)(ArithmeticTermNodesProgram.node_rule q)
 Zero Zero(e 1)(Succ(e 0))Context[binary(ArithmeticBinaryConstructors.tag q)(Var 0)(Var 1);Succ(Add(Var 2)(Var 3))][t;i]);
 pose proof(args 0 eq_refl(here _ _))as T;pose proof(args 1 eq_refl(here _ _))as I;
 pose(get:=ArithmeticRelativeHornArguments.recursive_premise (M::J)(ArithmeticTermNodesProgram.node_rule q)Zero Zero(e 1)(Succ(e 0))(ArithmeticTermNodesProgram.query t i));
 pose proof(get 0 Context[Var 0;Var 2] ltac:(destruct q;cbn;lia) eq_refl(here _ _))as A;
 pose proof(get 1 Context[Var 1;Var 3] ltac:(destruct q;cbn;lia) eq_refl(here _ _))as B end.
 rewrite ArithmeticTermNodesViews.node_size in T,I,A,B;cbn [nth] in T,I.
 pose proof(m _ P)as p;unfold past in p;rewrite BoundedWalk.past_ren in p.
 eapply right_equality;[exact T|]. eapply left_equality;[apply exponential;exact I|].
 eapply binary_mass; eapply child;[exact p|eapply right_equality;[exact T|apply ArithmeticBinaryConstructors.first_bound]|exact A|
 exact p|eapply right_equality;[exact T|apply ArithmeticBinaryConstructors.second_bound]|exact B].
Qed.
Theorem bound G V H t i (M:derives G(count_model V H))(D:derives G(node V H t i)):derives G(Le(Exp i)t).
Proof.
 pose(e:=fun j=>nth j[V;H]Zero).
 assert(bs:forall t,bounded(schema t))by(intro;apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|constructor]).
 assert(step:forall J E root tag,derives J(subst_formula E(count_model(Var 0)(Var 1)))->derives J(past E root)->
   derives J(BoundedWalk.instance 1 schema tag E root Var)).
 { intros J E root tag m p;rewrite ArithmeticTermNodesProgram.model_subst in m;rewrite exact_fields;apply imp_intro.
   eapply ArithmeticTermNodesProgram.cases;[|apply under;exact m|apply here].
   split;[apply leaf|];split;[apply leaf|];split;[apply binary_case,under,p|];split;[apply binary_case,under,p|];split;[apply binary_case,under,p|exact tt]. }
 pose proof(BoundedWalk.all 1 schema (count_model(Var 0)(Var 1)) bs step G e ltac:(rewrite ArithmeticTermNodesProgram.model_subst;exact M))as h.
 pose proof(all_elim _ _ t h)as a;rewrite BoundedWalk.prop_inst in a.
 pose proof(BoundedWalk.read _ 1 schema true e t (fun _=>i)a ltac:(intros;exact(Workspace.field _ _ _ _ _ 1 D)))as r.
 rewrite exact_fields in r;exact(imp_elim _ _ _ r D).
Qed.
Print Assumptions bound.
