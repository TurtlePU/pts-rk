(** The decoded mark at a typed lambda head equals its assigned grade.
    The classifier can change arbitrarily along the conversion spine. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptArithmeticPass Require LinkFunction GradeDispatch Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors
 ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticCallArguments ArithmeticSourceModelWitnesses
 ArithmeticTreeDeductions ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.

Lemma rank_unique G W R a b c d i j g i' j' r
 (M:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (tag:derives G(Eq(SubjectTags.grades a b)(SubjectTags.grades c d)))
 (N:derives G(numbers W R a b i j g))(N':derives G(numbers W R c d i' j' r)):
 derives G(Eq g r).
Proof.
 pose(F:=LinkFunction.grade_parts _ _ _ _ _ tag).
 assert(dec:forall x y m n,derives G(Eq x y)->derives G(fact R(Succ W)Natural[x;m])->
 derives G(fact R(Succ W)Natural[y;n])->derives G(Eq m n)).
 { intros x y m n eq X Y;eapply ArithmeticNaturalFunctionality.natural_unique;[exact M| |exact Y].
   eapply two_equal;[exact eq|apply eq_reflexivity|exact X]. }
 pose(I:=dec _ _ _ _ (and_left _ _ _ F)(and_left _ _ _ N)(and_left _ _ _ N')).
 pose(J:=dec _ _ _ _ (and_right _ _ _ F)(and_left _ _ _(and_right _ _ _ N))(and_left _ _ _(and_right _ _ _ N'))).
 eapply ArithmeticMaximumFunctionality.maximum_unique;[exact M| |exact(and_right _ _ _(and_right _ _ _ N'))].
 eapply (ArithmeticCallArguments.three_equal _ _ _ _ (Succ i) j g);
 [apply successor,I|exact J|apply eq_reflexivity|exact(and_right _ _ _(and_right _ _ _ N))].
Qed.

(** The environment keeps both wires, all grade observations, and the
    context fixed. Only the physical certificate and its classifier vary. *)
Definition models (e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))
 (And(CertificateLabels.model(e 4)(e 5))(And(ArithmeticCheckerFacts.model(e 2)(e 3)(Succ(e 2)))
 (numbers(e 2)(e 3)(e 12)(e 13)(e 15)(e 16)(e 17)))).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models,TypingProgram.model,CertificateLabels.model,numbers;cbn [subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
 ArithmeticHornModelSubstitution.original_model_subst,!fact_subst;reflexivity. Qed.
Lemma models_ren f e:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition subject (e:env):=lam(e 10)(e 11).
Definition label (e:env):=lam(SubjectTags.grades(e 12)(e 13))(e 14).
Definition task (e:env) c T:=Imp(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(subject e)T(e 9))
 (Imp(row(e 4)(e 5)c(label e))(Eq(e 9)(e 17))).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma matrix b e c v:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,typed,row,subject,label,lam,SubjectTags.grades;cbn [subst_formula];
 rewrite !fact_subst;cbn [map];rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;
 reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma label_ren f e:rn f(label e)=label(act f e).
Proof. unfold label,lam;rewrite ArithmeticBinaryConstructors.binary_rename,GradeDispatch.tag_ren;reflexivity. Qed.
Lemma step G e c T (M:derives G(models e))(I:derives G(past(both 1 schema)e c))
 (P:derives G(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(subject e)T(e 9)))
 (L:derives G(row(e 4)(e 5)c(label e))):derives G(Eq(e 9)(e 17)).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (and_left _ _ _ M) P).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a mv F child raw; cbn [rename_formula].
 all:pose proof(F 4)as S;cbn [head_row typing snd nth] in S;unfold subject,lam in S;rewrite ArithmeticBinaryConstructors.binary_rename in S.
 1,2,3,5:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact S];discriminate.
 all:pose proof(mv _ M)as MM;rewrite models_ren in MM;
 pose proof(mv _ L)as LL;unfold row in LL;rewrite fact_rename in LL;cbn [map] in LL;rewrite label_ren in LL;
 pose(ml:=and_left _ _ _(and_right _ _ _ MM));
 pose proof(F 3)as C;cbn [head_row typing snd nth] in C;
 pose proof(F 6)as grade;cbn [head_row typing snd nth] in grade.
 - pose proof(two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ C)(eq_reflexivity _ (label(act f e))) LL) as head.
   eapply(LabelViews.lambda _ _ _ _ _ _ _ _ _ _ _ ml head).
   intros K l move h body eqh.
   unfold label,lam in eqh;rewrite ArithmeticBinaryConstructors.binary_rename,GradeDispatch.tag_ren in eqh.
   pose proof(move _ MM)as NN;rewrite models_ren in NN.
   eapply transitivity;[apply symmetry;exact(move _ grade)|].
   eapply rank_unique;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ NN)))|
     exact(ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ eqh)| |exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ NN)))].
   assert(N:derives J(numbers (rn f(e 2))(rn f(e 3))(a 3)(a 4)(a 9)(a 10)(a 11))).
   { apply and_intro;[exact(raw 0 _ _ eq_refl)|apply and_intro;[exact(raw 1 _ _ eq_refl)|exact(raw 2 _ _ eq_refl)]]. }
   pose proof(move _ N)as N';rewrite numbers_ren in N';exact N'.
 - pose proof(two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ C)(eq_reflexivity _ (label(act f e))) LL) as head.
   pose proof(LabelViews.conversion _ _ _ _ _ _ _ _ ml head)as sub.
   pose proof(mv _ I)as ih;rewrite past_ren in ih.
   pose proof(child 0 _ _ eq_refl)as old.
   assert(lt:derives J(Le(Succ(a 5))(rn f c)))by(eapply right_equality;[exact C|exact(child_code J CConversion [a 3;a 4;a 5;a 6] 2 ltac:(cbn;lia))]).
   pose proof(BoundedWalk.child J 1 schema true (act f e)(rn f c)(a 5)(fun _=>a 3) ih lt
     (fun j _=>Workspace.field _ _ _ _ _ 5 old))as recurse;rewrite matrix in recurse.
   eapply imp_elim;[eapply imp_elim;[exact recurse|]|exact sub].
   eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact old].
   repeat split;first[exact(F 0)|exact(F 1)|exact(F 2)|exact S|exact grade|apply eq_reflexivity|exact tt].
Qed.
Lemma advance G e c b (M:derives G(subst_formula e(models Var)))(H:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof. rewrite matrix;rewrite models_sub in M;do 2 apply imp_intro;eapply step;
 [apply under,under;exact M|apply under,under;exact H|apply under,here|apply here]. Qed.
Theorem head_grade G TV TH W R LV LH n D E c A b ca cb h T g i j r
 (mt:derives G(TypingProgram.model TV R(Succ W)TH))(ml:derives G(CertificateLabels.model LV LH))
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (P:derives G(paired LV LH TV TH n D E c(lam A b)(lam(SubjectTags.grades ca cb)h)T g))
 (nums:derives G(numbers W R ca cb i j r)):derives G(Eq g r).
Proof.
 pose(e:=fun idx=>nth idx[TV;TH;W;R;LV;LH;n;D;E;g;A;b;ca;cb;h;i;j;r]Zero).
 assert(M:derives G(models e))by(apply and_intro;[exact mt|apply and_intro;[exact ml|apply and_intro;assumption]]).
 pose proof(BoundedWalk.all 1 schema (models Var) small advance G e ltac:(rewrite models_sub;exact M))as H.
 pose proof(all_elim _ _ c H)as C;rewrite prop_inst in C.
 pose(Pt:=and_left _ _ _ P).
 pose proof(BoundedWalk.read G 1 schema true e c(fun _=>T) C(fun _ _=>Workspace.field _ _ _ _ _ 5 Pt))as call.
 rewrite matrix in call;exact(imp_elim _ _ _(imp_elim _ _ _ call Pt)(and_right _ _ _ P)).
Qed.
Print Assumptions head_grade.
