(** Induction on the Q-height of the physical full input. Opening the
    outer pair supplies a strictly smaller height for both real children;
    the depth and the written output may change at each recursive call. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticEquality
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticArgumentPruning ArithmeticQuantifierBlocks.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedErasure Require Price Fields.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ht:=Price.height.
Definition models(e:env):=And(model(e 2)(e 3)(Succ(e 2)))(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1)).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models,TypingProgram.model;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,
 ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,model_ren;reflexivity. Qed.
Definition task (e:env)h n t y:=Imp(erases(e 0)(e 1)n t y)(Imp(Le t(Q h))(Le y(Q(ht h)))).
Definition schema(_:bool):=task(fun i=>Var(4+i))(Var 3)(Var 0)(Var 1)(Var 2).
Lemma instance_at e h v b:instance 3 schema b e h v=task e h(v 0)(v 1)(v 2).
Proof. unfold instance,schema,task,erases;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Definition slots n t y i:=nth i[n;t;y]Zero.
Lemma fits G e n t y (row:derives G(erases(e 0)(e 1)n t y)):forall i,i<3->le G(slots n t y i)(e 0).
Proof. intros [|[|[|i]]] b;try lia;first[exact(Workspace.field _ _ _ _ _ 0 row)|exact(Workspace.field _ _ _ _ _ 1 row)|
 exact(Workspace.field _ _ _ _ _ 2 row)]. Qed.
Lemma get G e h n t y b (row:derives G(erases(e 0)(e 1)n t y))(size:le G t(Q h))
 (p:derives G(instance 3 schema b e h(slots n t y))):le G y(Q(ht h)).
Proof. rewrite instance_at in p;exact(imp_elim _ _ _(imp_elim _ _ _ p row)size). Qed.
Lemma local_row G e h s a (M:derives G(models e))(I:derives G(past(both 3 schema)e h))
 (site:sites G(e 0)(e 3)(Succ(e 2))(e 1)s a)(input:le G(full s a)(Q h)):
 le G(raw s a)(Q(ht h)).
Proof.
 rewrite Fields.head in input; eapply Nested.peel;[exact input|].
 intros J f m d E _ size. change(derives J(Le(rn f(raw s a))(Q(ht(rn f h))))).
 rewrite raw_ren;rewrite Fields.payload_ren in size.
 pose proof(m _ M)as models';rewrite models_ren in models'.
 pose proof(m _ I)as smaller;rewrite past_ren in smaller.
 assert(lt:le J(Succ d)(rn f h))by(exact(right_equality _ _ _ _ (symmetry _ _ _ E)(reflexive _ _))).
 eapply right_equality with(t:=Q(ht(Succ d))).
 - apply symmetry;unfold Double.ceiling,Price.height;do 2 apply exponential;apply multiplication_right,successor,E.
 - eapply(Fields.from_sites J _ _ _ _ s(acted f a)d(and_left _ _ _ models')
   (move_sites _ _ _ _ _ _ _ _ _ m site)size).
   intros n t y row bound;apply(get J(act f e)d n t y true row bound).
   exact(BoundedWalk.child J 3 schema true (act f e)(rn f h)d(slots n t y)smaller lt(fits _ _ _ _ _ row)).
Qed.
Lemma step G e h n t y (M:derives G(models e))(I:derives G(past(both 3 schema)e h))
 (row:derives G(erases(e 0)(e 1)n t y))(size:le G t(Q h)):le G y(Q(ht h)).
Proof.
 eapply(inspect_code G(e 0)(e 3)(Succ(e 2))(e 1)n t y _ (and_right _ _ _ M)row).
 intros J f s a m _ src dst site;change(derives J(Le(rn f y)(Q(ht(rn f h))))).
 pose proof(m _ M)as new;rewrite models_ren in new.
 pose proof(m _ I)as prior;rewrite past_ren in prior.
 eapply left_equality;[exact dst|];apply(local_row J(act f e)(rn f h)s a new prior site).
 eapply left_equality;[apply symmetry;exact src|exact(m _ size)].
Qed.
Lemma point G e h b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 3 schema)e h)):
 derives G(instance 3 schema b e h Var).
Proof. rewrite models_sub in M;rewrite instance_at;do 2 apply imp_intro;eapply step;
 [do 2 apply under;exact M|do 2 apply under;exact I|apply under,here|apply here]. Qed.
Theorem bound G W R V H n t y h (raw_model:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (row:derives G(erases V H n t y))(size:le G t(Q h)):le G y(Q(ht h)).
Proof.
 pose(e:=fun i=>nth i[V;H;W;R]Zero).
 assert(M:derives G(subst_formula e(models Var)))by(rewrite models_sub;exact(and_intro _ _ _ raw_model six)).
 pose proof(all_elim _ _ h(BoundedWalk.all 3 schema(models Var)small point G e M))as complete;rewrite prop_inst in complete.
 exact(get G e h n t y true row size(BoundedWalk.read _ 3 schema true e h(slots n t y)complete(fits _ e _ _ _ row))).
Qed.
Definition statement:=let v:=Var in ArithmeticQuantifierBlocks.alls 8
 (Imp(model(v 0)(v 1)(Succ(v 0)))(Imp(TypingProgram.model(v 2)(v 1)(Succ(v 0))(v 3))
 (task(fun i=>nth i[v 2;v 3;v 0;v 1]Zero)(v 7)(v 4)(v 5)(v 6)))).
Theorem universal:derives [] statement.
Proof. do 8 apply all_intro;do 4 apply imp_intro;eapply bound;[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions bound.
Print Assumptions universal.
