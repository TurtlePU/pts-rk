(** A literal reader row determines its own numerical label bound. Only
    the certificate and the two physical child rows enter the induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticEquality
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticArgumentPruning ArithmeticQuantifierBlocks
 ArithmeticCallBounds ArithmeticBinaryConstructors.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedErasure Require Price.
From ManuscriptPricedLabels Require Budget.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Import SubjectTags (source_rule,sort_case,variable_case,product_case,lambda_case,application_case,conversion_case).
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ht:=Budget.height.
Local Abbreviation row:=CertificateLabels.row.
Definition fixed(e:env):=CertificateLabels.model(e 0)(e 1).
Lemma fixed_sub e:subst_formula e(fixed Var)=fixed e.
Proof. unfold fixed,CertificateLabels.model;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Definition task (e:env) h c l:=Imp(row(e 0)(e 1)c l)(Imp(Le c(Q h))(Le l(Q(ht h)))).
Definition schema(_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma instance_at e h v b:instance 2 schema b e h v=task e h(v 0)(v 1).
Proof. unfold instance,schema,task,row;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Definition slots c l i:=nth i[c;l]Zero.
Lemma fits G e c l (r:derives G(row(e 0)(e 1)c l)):forall i,i<2->le G(slots c l i)(e 0).
Proof. intros [|[|i]] b;try lia;first[exact(Workspace.field _ _ _ _ _ 0 r)|exact(Workspace.field _ _ _ _ _ 1 r)]. Qed.
Lemma get G e h c l b(r:derives G(row(e 0)(e 1)c l))(size:le G c(Q h))
 (p:derives G(instance 2 schema b e h(slots c l))):le G l(Q(ht h)).
Proof. rewrite instance_at in p;exact(imp_elim _ _ _(imp_elim _ _ _ p r)size). Qed.
Definition arity k:=match k with sort_case|variable_case=>1|product_case|conversion_case=>4|lambda_case=>6|application_case=>8 end.
Definition tag k:=match k with sort_case=>CSort|variable_case=>CVar|product_case=>CProduct|lambda_case=>CAbstraction|application_case=>CApplication|conversion_case=>CConversion end.
Definition fields k(a:env):=map a(seq 0(arity k)).
Lemma outer k a:CertificateLabels.certificate k a=unary(tag k)(codes(fields k a)).
Proof. destruct k;reflexivity. Qed.
Lemma at_slot G k a i (ok:i<arity k):le G(a i)(codes(fields k a)).
Proof. pose proof(RuleStorage.component(fields k a)i G)as p;unfold fields in p;rewrite RuleStorage.slot in p by exact ok;exact p. Qed.
Definition lam_shape:=Price.lam0(Price.app0(Price.sort0(Price.slot 0))(Price.sort0(Price.slot 1)))(Price.slot 2).
Lemma project G k a d f
 (field:forall i,i<arity k->le G(rn f(a i))(Q d))
 (child:forall i c l,nth_error(CertificateLabels.children k a)i=Some[c;l]->le G(rn f l)(Q(ht d))):
 le G(rn f(CertificateLabels.marks k a))(Q(ht(Succ d))).
Proof.
 assert(small_field:forall i,i<arity k->le G(rn f(a i))(Q(ht d)))by
 (intros i ok;eapply transitive;[exact(field i ok)|apply Double.mono,Budget.below]).
 destruct k;unfold CertificateLabels.marks,SubjectTags.zero_sort,SubjectTags.grades,TypingProgram.var,TypingProgram.lam,TypingProgram.ap;
 repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename].
 all:try solve[apply(Budget.post G d(Price.sort0(Price.nat0 0))[]);[intros [|i];apply zero|vm_compute;lia]].
 - apply(Budget.post G d(Price.unary0 TVar(Price.slot 0))[rn f(a 0)]);[|vm_compute;lia].
   intros [|[|i]];try apply zero;apply small_field;cbn;lia.
 - apply(Budget.post G d lam_shape[rn f(a 0);rn f(a 1);rn f(a 6)]);[|vm_compute;lia].
   intros [|[|[|[|i]]]];try apply zero;try(apply small_field;cbn;lia);exact(child 0 _ _ eq_refl).
 - apply(Budget.post G d(Price.app0(Price.slot 0)(Price.slot 1))[rn f(a 8);rn f(a 9)]);[|vm_compute;lia].
   intros [|[|[|i]]];try apply zero;first[exact(child 0 _ _ eq_refl)|exact(child 1 _ _ eq_refl)].
 - eapply transitive;[exact(child 0 _ _ eq_refl)|exact(Budget.pays G d 0 ltac:(lia))].
Qed.
Lemma local_row G e h k a (I:derives G(past(both 2 schema)e h))
 (rows:LabelViews.inputs G(e 0)(e 1)k a)(size:le G(CertificateLabels.certificate k a)(Q h)):
 le G(CertificateLabels.marks k a)(Q(ht h)).
Proof.
 rewrite outer in size;eapply Nested.peel;[exact size|].
 intros J f m d E _ pay. change(le J(rn f(CertificateLabels.marks k a))(Q(ht(rn f h)))).
 assert(field:forall i,i<arity k->le J(rn f(a i))(Q d))by
 (intros i ok;eapply transitive;[exact(m _ (at_slot G k a i ok))|exact pay]).
 pose proof(m _ I)as prior;rewrite past_ren in prior.
 assert(lt:le J(Succ d)(rn f h))by(exact(right_equality _ _ _ _ (symmetry _ _ _ E)(reflexive _ _))).
 eapply right_equality with(t:=Q(ht(Succ d))).
 - apply symmetry;unfold Double.ceiling,Budget.height;do 2 apply exponential;apply multiplication_right,successor,E.
 - apply(project J k a d f field);intros i c l sel.
   pose proof(m _ (rows i c l sel))as r;unfold row in r;rewrite fact_rename in r.
   assert(b:le J(rn f c)(Q d)).
   { destruct k;destruct i as [|[|[|i]]];cbn in sel;try discriminate;inversion sel;subst;apply field;cbn;lia. }
   eapply(get J(act f e)d _ _ true r b).
   exact(BoundedWalk.child J 2 schema true (act f e)(rn f h)d _ prior lt(fits _ (act f e) _ _ r)).
Qed.
Lemma step G e h c l (M:derives G(fixed e))(I:derives G(past(both 2 schema)e h))
 (r:derives G(row(e 0)(e 1)c l))(size:le G c(Q h)):le G l(Q(ht h)).
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ M r);intros k J f a m C L rows.
 change(le J(rn f l)(Q(ht(rn f h))));pose proof(m _ I)as prior;rewrite past_ren in prior.
 eapply left_equality;[exact L|];apply(local_row J(act f e)(rn f h) k a prior rows).
 eapply left_equality;[apply symmetry;exact C|exact(m _ size)].
Qed.
Lemma point G e h b (M:derives G(subst_formula e(fixed Var)))(I:derives G(past(both 2 schema)e h)):
 derives G(instance 2 schema b e h Var).
Proof. rewrite fixed_sub in M;rewrite instance_at;do 2 apply imp_intro;eapply step;
 [do 2 apply under;exact M|do 2 apply under;exact I|apply under,here|apply here]. Qed.
Theorem bound G V H c l h (labels:derives G(CertificateLabels.model V H))
 (r:derives G(row V H c l))(size:le G c(Q h)):le G l(Q(ht h)).
Proof.
 pose(e:=fun i=>nth i[V;H]Zero).
 assert(M:derives G(subst_formula e(fixed Var)))by(rewrite fixed_sub;exact labels).
 pose proof(all_elim _ _ h(BoundedWalk.all 2 schema(fixed Var)small point G e M))as complete;rewrite prop_inst in complete.
 exact(get G e h c l true r size(BoundedWalk.read _ 2 schema true e h(slots c l)complete(fits _ e _ _ r))).
Qed.
Print Assumptions bound.
