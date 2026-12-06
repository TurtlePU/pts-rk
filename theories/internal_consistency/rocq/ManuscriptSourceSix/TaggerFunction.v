(** For one actual proof code, any two rows have identical output wires.
    The induction measure is the physical code, including at a conversion. *)
From ManuscriptSourceSix Require Export TaggerSplit.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticBinaryConstructors ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition same x h y l:=And(Eq x y)(Eq h l).
Definition query V H c:=ArithmeticBoundedQuantifierBlocks.alls 4 V
 (Imp(row(up 4 V)(up 4 H)(up 4 c)(Var 0)(Var 1))(Imp(row(up 4 V)(up 4 H)(up 4 c)(Var 2)(Var 3))(same(Var 0)(Var 1)(Var 2)(Var 3)))).
Definition property V H:=query(shift_term V)(shift_term H)(Var 0).
Definition prior V H c:=ArithmeticInductionSyntax.before(property V H)c.
Lemma query_sub V H c f:subst_formula f(query V H c)=query(st f V)(st f H)(st f c).
Proof. unfold query,row,same;rewrite ArithmeticUniversalBlocks.block_subst;cbn[subst_formula];rewrite !fact_subst;
 cbn[map st];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma query_ren V H c f:rename_formula f(query V H c)=query(rn f V)(rn f H)(rn f c).
Proof. unfold query,row,same;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn[rename_formula];rewrite !fact_rename;
 cbn[map rn];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H c:inst c(property V H)=query V H c.
Proof. unfold inst,property;rewrite query_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f:rename_formula(lift_rename f)(property V H)=property(rn f V)(rn f H).
Proof. unfold property;rewrite query_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H c f:rename_formula f(prior V H c)=prior(rn f V)(rn f H)(rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H c:bounded(query V H c).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_and;constructor]]. Qed.
Lemma read G V H c x h y l (all:derives G(query V H c))(P:derives G(row V H c x h))(Q:derives G(row V H c y l)):
 derives G(same x h y l).
Proof. pose(a:=SignedRows.regs[x;h;y;l]). assert(B:forall i,i<4->derives G(Le(a i)V)).
 { intros [|[|[|[|i]]]] ok;try lia;apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 1 P)|exact(field_bound _ _ _ _ _ 2 P)|
 exact(field_bound _ _ _ _ _ 1 Q)|exact(field_bound _ _ _ _ _ 2 Q)]. }
 pose proof(ArithmeticUniversalBlocks.assigned 4 _ _ _ a B all)as F;unfold row,same in F;cbn[subst_formula]in F;rewrite !fact_subst in F;
 cbn[map subst_term]in F;rewrite !ArithmeticLocalAssignments.assign_up in F;exact(imp_elim _ _ _ (imp_elim _ _ _ F P)Q).
Qed.
Lemma descend G V H c k a b i x h y l (I:derives G(prior V H c))(ok:i<kids k)
 (source:derives G(Eq(node k a)c))(nodes:derives G(Eq(node k a)(node k b)))
 (L:derives G(row V H(a(S(fields k)+i))x h))(R:derives G(row V H(b(S(fields k)+i))y l)):
 derives G(same x h y l).
Proof.
 pose(bound:=right_equality _ _ _ _ source(TaggerSplit.below _ _ _ i ok)).
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I bound)as smaller;rewrite at_term in smaller.
 apply(read _ _ _ _ _ _ _ _ smaller L);eapply ArithmeticCallArguments.three_equal;
 [apply symmetry;exact(TaggerSplit.child_code _ _ _ _ i ok nodes)|apply eq_reflexivity|apply eq_reflexivity|exact R].
Qed.
Lemma uni G k x y (E:derives G(Eq x y)):derives G(Eq(unary k x)(unary k y)).
Proof. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact E]. Qed.
Local Ltac split_node:=apply ArithmeticBinaryConstructors.binary_equal.
Local Ltac part z:=first[exact z|exact(and_left _ _ _ z)|exact(and_right _ _ _ z)].
Lemma compare G V H c k a b (I:derives G(prior V H c))(top:derives G(Eq(node k a)c))(nodes:derives G(Eq(node k a)(node k b)))
 (P:child_rows G V H k a)(Q:child_rows G V H k b):
 derives G(same(data k a)(marks k a)(data k b)(marks k b)).
Proof.
 pose(field:=TaggerSplit.parameter G k a b).
 destruct k;cbn[data marks grades];unfold same.
 1,2:apply and_intro;first[apply eq_reflexivity|apply uni;exact(field 2 ltac:(cbn;lia) nodes)].
 all:lazymatch type of top with derives _ (Eq(node ?k _)_)=>pose(first_child:=descend G V H c k a b 0 _ _ _ _ I ltac:(cbn;lia) top nodes(P 0 _ eq_refl)(Q 0 _ eq_refl)) end.
 4:exact first_child.
 1:pose(second:=descend G V H c product_case a b 1 _ _ _ _ I ltac:(cbn;lia) top nodes(P 1 _ eq_refl)(Q 1 _ eq_refl)).
 2:pose(second:=descend G V H c lambda_case a b 2 _ _ _ _ I ltac:(cbn;lia) top nodes(P 1 _ eq_refl)(Q 1 _ eq_refl)).
 3:pose(second:=descend G V H c application_case a b 1 _ _ _ _ I ltac:(cbn;lia) top nodes(P 1 _ eq_refl)(Q 1 _ eq_refl)).
 all:apply and_intro;repeat first[solve[apply eq_reflexivity]|solve[part first_child]|solve[part second]|split_node|apply uni|
 exact(field 4 ltac:(cbn;lia) nodes)|exact(field 5 ltac:(cbn;lia) nodes)|exact(field 6 ltac:(cbn;lia) nodes)].

Qed.
Lemma step G V H c x h y l (M:derives G(SubjectTags.model V H))(I:derives G(prior V H c))
 (P:derives G(row V H c x h))(Q:derives G(row V H c y l)):derives G(same x h y l).
Proof.
 eapply TaggerSplit.actual;[exact M|exact P|]. intros k J f a mv root dx hx children.
 pose proof(mv _ M)as M1;rewrite TaggerSplit.model_ren in M1. pose proof(mv _ I)as I1;rewrite prior_ren in I1.
 pose proof(mv _ Q)as Q1;unfold row in Q1;rewrite fact_rename in Q1.
 assert(other:derives J(row(rn f V)(rn f H)(node k a)(rn f y)(rn f l))).
 { eapply ArithmeticCallArguments.three_equal;[exact(symmetry _ _ _ root)|apply eq_reflexivity|apply eq_reflexivity|exact Q1]. }
 eapply TaggerSplit.at_node;[exact M1|exact other|].
 intros K j b mo nodes dy hy cs.
 pose proof(mo _ I1)as past;rewrite prior_ren in past. pose proof(mo _ root)as source;cbn[rename_formula]in source;rewrite TagInductionRules.node_ren in source.
 pose proof(compare _ _ _ _ _ _ _ past (transitivity _ _ _ _ nodes source) nodes cs (children_move _ _ _ _ _ _ _ mo children))as cmp.
 pose proof(mo _ dx)as X;pose proof(mo _ hx)as U;cbn[rename_formula]in X,U.
 assert(data_ren:forall e, rn j(data k e)=data k(act(rn j)e))by(intro e;destruct k;unfold data,grades;repeat rewrite ArithmeticBinaryConstructors.binary_rename;
 repeat rewrite ArithmeticArgumentPruning.unary_rename;reflexivity).
 assert(marks_ren:forall e,rn j(marks k e)=marks k(act(rn j)e))by(intro e;destruct k;unfold marks,grades;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename;repeat rewrite ArithmeticArgumentPruning.unary_rename;reflexivity).
 rewrite data_ren in X;rewrite marks_ren in U. unfold same;cbn[rename_formula];apply and_intro.
 - exact(transitivity _ _ _ _ (symmetry _ _ _ X)(transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ cmp))dy)).
 - exact(transitivity _ _ _ _ (symmetry _ _ _ U)(transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ cmp))hy)).
Qed.
Lemma advance G V H c (M:derives G(SubjectTags.model V H))(I:derives G(prior V H c)):derives G(query V H c).
Proof.
 pose proof(ArithmeticBoundedQuantifierBlocks.push 4 V _ _ M)as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite TaggerSplit.model_ren in m.
 pose proof(ArithmeticBoundedQuantifierBlocks.push 4 V _ _ I)as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite prior_ren in p.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;eapply step;[do 2 apply under;exact m|do 2 apply under;exact p|apply under,here|apply here].
Qed.
Theorem functional G V H (M:derives G(SubjectTags.model V H)):derives G(All(property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof(renaming _ _ S M)as m;rewrite TaggerSplit.model_ren in m;apply all_intro,imp_intro;eapply advance;[apply under;exact m|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem unique G V H c x h y l (M:derives G(SubjectTags.model V H))
 (P:derives G(row V H c x h))(Q:derives G(row V H c y l)):derives G(same x h y l).
Proof. pose proof(all_elim _ _ c(functional _ _ _ M))as A;rewrite at_term in A;exact(read _ _ _ _ _ _ _ _ A P Q). Qed.
Print Assumptions functional.
Print Assumptions unique.
