(** Induction on the key of the actual tagger row. Conversions retain the
    subject and recurse at the strictly smaller physical subject proof. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptAnnotatedRefl Require Import State Nodes.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticPrefixRules ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation trow e c t l:=(SubjectTags.row(e 1)(e 2)c t l).
Definition task e c n t l:=Imp(sc e n t)(Imp(trow e c t l)(result e n t)).
Definition schema(_:bool):=task(fun i=>Var(4+i))(Var 3)(Var 0)(Var 1)(Var 2).
Lemma instance_at b e c a:instance 3 schema b e c a=task e c(a 0)(a 1)(a 2).
Proof. unfold instance,schema,task,sc,SubjectTags.row;cbn[subst_formula];rewrite !fact_subst,applied;reflexivity. Qed.
Lemma bounded_task b:bounded(schema b).
Proof. unfold schema,task,result;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_ex,fact_bounded]]. Qed.
Lemma use_at G e c n t l (F:derives G(frame e))(I:derives G(at_index(both 3 schema)e c))
 (scope:derives G(sc e n t))(tags:derives G(trow e c t l)):derives G(result e n t).
Proof.
 pose(a:=fun i=>nth i[n;t;l]Zero).
 assert(fit:forall i,i<3->derives G(Le(a i)(e 0))).
 { intros [|[|[|j]]] lim;first[exact(Payment.within _ _ _ _ _ 0 scope)|exact(Payment.within _ _ _ _ _ 1 scope)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tags)(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))))))|lia]. }
 pose proof(BoundedWalk.read _ 3 schema true e c a I fit)as go;rewrite instance_at in go.
 exact(imp_elim _ _ _(imp_elim _ _ _ go scope)tags).
Qed.
Definition prior e c:=past(both 3 schema)e c.
Lemma port G e c k a p i n t l (F:derives G(frame e))(ih:derives G(prior e c))
 (idx:i<SubjectTags.kids k)(slot:a(S(SubjectTags.fields k)+i)=p)(root:derives G(Eq(SubjectTags.node k a)c))
 (scope:derives G(sc e n t))(tag:derives G(trow e p t l)):derives G(result e n t).
Proof.
 pose(strict:=right_equality _ _ _ _ root(TaggerView.below G k a i idx));rewrite slot in strict.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ ih strict)as d;rewrite prop_inst in d.
 exact(use_at _ _ _ _ _ _ F d scope tag).
Qed.
Lemma node G e c k a n (F:derives G(frame e))(ih:derives G(prior e c))
 (root:derives G(Eq(SubjectTags.node k a)c))(scope:derives G(sc e n(SubjectTags.data k a)))
 (kids:TaggerView.child_rows G(e 1)(e 2)k a):derives G(result e n(SubjectTags.data k a)).
Proof.
 destruct k.
 - exact(atomic _ _ n false _ F scope).
 - exact(atomic _ _ n true _ F scope).
 - pose(ch:=dom _ _ _ _ _ _ _ F scope).
   eapply(product _ _ _ _ _ _ _ F scope).
   + exact(port G e c SubjectTags.product_case a _ 0 _ _ _ F ih ltac:(cbn;lia)eq_refl root(left_scope _ _ _ _ _ _ _ F scope)(kids 0 _ eq_refl)).
   + exact(port G e c SubjectTags.product_case a _ 1 _ _ _ F ih ltac:(cbn;lia)eq_refl root(and_right _ _ _ ch)(kids 1 _ eq_refl)).
 - pose(ch:=part _ _ ArithmeticBinaryConstructors.LamNode _ _ _ F scope).
   eapply(binary_case _ _ true _ _ _ F scope).
   + exact(port G e c SubjectTags.lambda_case a _ 0 _ _ _ F ih ltac:(cbn;lia)eq_refl root(and_left _ _ _ ch)(kids 0 _ eq_refl)).
   + exact(port G e c SubjectTags.lambda_case a _ 2 _ _ _ F ih ltac:(cbn;lia)eq_refl root(and_right _ _ _ ch)(kids 1 _ eq_refl)).
 - pose(ch:=part _ _ ArithmeticBinaryConstructors.AppNode _ _ _ F scope).
   eapply(binary_case _ _ false _ _ _ F scope).
   + exact(port G e c SubjectTags.application_case a _ 0 _ _ _ F ih ltac:(cbn;lia)eq_refl root(and_left _ _ _ ch)(kids 0 _ eq_refl)).
   + exact(port G e c SubjectTags.application_case a _ 1 _ _ _ F ih ltac:(cbn;lia)eq_refl root(and_right _ _ _ ch)(kids 1 _ eq_refl)).
 - exact(port G e c SubjectTags.conversion_case a _ 0 _ _ _ F ih ltac:(cbn;lia)eq_refl root scope(kids 0 _ eq_refl)).
Qed.
Lemma step G e c n t l (F:derives G(frame e))(ih:derives G(prior e c))(scope:derives G(sc e n t))
 (tag:derives G(trow e c t l)):derives G(result e n t).
Proof.
 eapply(TaggerView.actual _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ F)) tag).
 intros k J f a m root full marks children.
 pose proof(m _ F)as M;rewrite moved in M. pose proof(m _ ih)as I;unfold prior in I;rewrite past_ren in I.
 pose proof(m _ scope)as s;rewrite scoped_ren in s.
 pose(s0:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ full)s).
 pose(done0:=node _ _ _ _ _ _ M I root s0 children).
 rewrite result_ren;eapply(State.read _ _ _ _ _ done0);intros K g v y code;rewrite result_ren.
 exact(put _ _ _ _ _ (ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(v _ full)code)).
Qed.
Lemma point G e c b(F:derives G(subst_formula e(frame Var)))(ih:derives G(prior e c)):
 derives G(instance 3 schema b e c Var).
Proof. rewrite frame_sub in F;rewrite instance_at;apply imp_intro,imp_intro;eapply step;
 [apply under,under;exact F|apply under,under;exact ih|apply under,here|apply here]. Qed.
Theorem run G e c n t l(F:derives G(frame e))(scope:derives G(sc e n t))(tag:derives G(trow e c t l)):
 derives G(result e n t).
Proof.
 pose proof(all_elim _ _ c(BoundedWalk.all 3 schema(frame Var)bounded_task point G e ltac:(rewrite frame_sub;exact F)))as d.
 rewrite prop_inst in d;exact(use_at _ _ _ _ _ _ F d scope tag).
Qed.
Print Assumptions run.
