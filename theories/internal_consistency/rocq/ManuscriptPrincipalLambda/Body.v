(** Extract a literal paired body certificate through any number of final
    six-rule conversions. The body code is strictly below the original
    physical proof. No receiving-table allocation is required. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace GradeDispatch LinkFunction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticContextInsertionSyntax
 ArithmeticTypedVariable ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticCallCongruence ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Definition models(e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))(CertificateLabels.model(e 4)(e 5)).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models,TypingProgram.model,CertificateLabels.model;cbn [subst_formula];rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition stored(e:env) c B i j p:=And(Le(Succ p)c)(And
 (numbers(e 2)(e 3)(e 12)(e 13)i j(e 9))
 (paired(e 4)(e 5)(e 0)(e 1)(Succ(e 6))(TypingProgram.extend(e 7)(e 10))(TypingProgram.extend(e 8)i)p(e 11)(e 14)B j)).
Definition template:=stored(fun i=>Var(5+i))(Var 4)(Var 0)(Var 1)(Var 2)(Var 3).
Definition packet e c:=RoundLogic.locals 4(e 0)template[c]e.
Lemma stored_sub e c B i j p f:subst_formula f(stored e c B i j p)=
 stored(fun n=>subst_term f(e n))(subst_term f c)(subst_term f B)(subst_term f i)(subst_term f j)(subst_term f p).
Proof. unfold stored,numbers,paired,CertificateLabels.row,typed,TypingProgram.extend;cbn [subst_formula];rewrite !fact_subst;cbn [map];
 rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma exact_fields e c B i j p:RoundLogic.call template[B;i;j;p;c]e=stored e c B i j p.
Proof. unfold RoundLogic.call,template;rewrite stored_sub;reflexivity. Qed.
Lemma packet_sub e c f:subst_formula f(packet e c)=packet(fun n=>subst_term f(e n))(subst_term f c).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma packet_ren e c f:rename_formula f(packet e c)=packet(act f e)(rn f c).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G e c B i j p (P:derives G(stored e c B i j p))(ib:derives G(Le i(e 0))):derives G(packet e c).
Proof. pose(body:=L _ _ _(R _ _ _(R _ _ _ P))).
 eapply(RoundLogic.introduce _ 4 _ template _ _ (fun k=>nth k[B;i;j;p]Zero)).
 - intros [|[|[|[|n]]]]lim;try lia;first[exact(Workspace.field _ _ _ _ _ 5 body)|exact ib|
 exact(Workspace.field _ _ _ _ _ 6 body)|exact(Workspace.field _ _ _ _ _ 3 body)].
 - change(derives G(RoundLogic.call template[B;i;j;p;c]e));rewrite exact_fields;exact P.
Qed.
Lemma open_packet G e c Z(P:derives G(packet e c))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall B i j p,
 derives J(Le i(rn f(e 0)))->derives J(stored(act f e)(rn f c)B i j p)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ P);intros J f m a bounds st;
 cbn [RoundLogic.front seq map List.app] in st;rewrite exact_fields in st;exact(use _ _ m _ _ _ _ (bounds 1 ltac:(lia))st). Qed.
Lemma widen G e c parent (lt:derives G(Le(Succ c)parent))(P:derives G(packet e c)):derives G(packet e parent).
Proof. eapply(open_packet _ _ _ _ P);intros J f m B i j p ib body;rewrite packet_ren.
 eapply put;[apply and_intro;[|exact(R _ _ _ body)]|exact ib].
 eapply transitive;[exact(L _ _ _ body)|apply ArithmeticCallBounds.forget_successor;exact(m _ lt)].
Qed.
Definition task e c T:=Imp(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)T(e 9))
 (Imp(CertificateLabels.row(e 4)(e 5)c(HeadGrade.label e))(packet e c)).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma matrix b e c v:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,typed,CertificateLabels.row,HeadGrade.subject,HeadGrade.label,lam,SubjectTags.grades;cbn [subst_formula];
 rewrite !fact_subst,packet_sub;cbn [map];rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;
 reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply RoundLogic.locals_bounded]].
 unfold template,stored,numbers,paired;repeat first[apply bounded_and|apply fact_bounded|constructor]. Qed.
Local Ltac change_telescope e:=unfold TypingProgram.extend;eapply ArithmeticBinaryConstructors.binary_equal;e.
Lemma stored_ren e c B i j p f : rename_formula f (stored e c B i j p) =
 stored (act f e) (rn f c) (rn f B) (rn f i) (rn f j) (rn f p).
Proof. unfold stored,numbers,paired,CertificateLabels.row,typed,TypingProgram.extend;cbn [rename_formula];
 rewrite !fact_rename;cbn [map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma prod_ren ca cb A B f : rn f(prod ca cb A B)=prod(rn f ca)(rn f cb)(rn f A)(rn f B).
Proof. unfold prod,ap,sort;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma principal_data G e a T c (M:derives G(CertificateLabels.model(e 4)(e 5)))
 (label:derives G(CertificateLabels.row(e 4)(e 5)(node CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8])(HeadGrade.label e)))
 (ctx:forall j,derives G(Eq(nth j (snd(head_row intro_lam a)) Zero)(nth j[e 6;e 7;e 8;c;HeadGrade.subject e;T;e 9]Zero)))
 (P:derives G(typed(e 0)(e 1)(Succ(a 0))(TypingProgram.extend(a 1)(a 5))(TypingProgram.extend(a 2)(a 9))(a 8)(a 6)(a 7)(a 10)))
 (old:TypingViews.premises G(e 3)(Succ(e 2))(TypingProgram.original intro_lam a)):derives G(And (Le(a 9)(e 0)) (And(Eq(prod(e 12)(e 13)(e 10)(a 7))T)(stored e c(a 7)(a 9)(a 10)(a 8)))).
Proof.
 eapply(LabelViews.lambda _ _ _ _ _ _ _ _ _ _ _ M label);intros J f m marks child form;cbn [rename_formula];rewrite stored_ren,prod_ren.
 unfold HeadGrade.label,lam in form;rewrite ArithmeticBinaryConstructors.binary_rename,GradeDispatch.tag_ren in form.
 pose(tags:=LinkFunction.grade_parts _ _ _ _ _ (ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ form)).
 pose proof(m _ (ctx 4))as s;cbn [head_row typing snd nth rename_formula]in s;unfold HeadGrade.subject,lam in s;rewrite !ArithmeticBinaryConstructors.binary_rename in s.
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ s);pose(term:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ s).
 pose proof(m _ P)as ty;unfold typed in ty;rewrite fact_rename in ty;cbn [map]in ty;unfold TypingProgram.extend in ty;rewrite !ArithmeticBinaryConstructors.binary_rename in ty.
 pose(t:=act f a);pose(w:=act f e).
 assert(ib:derives J(Le(t 9)(w 0))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(ArithmeticBinaryConstructors.second_bound J GExtend(t 2)(t 9))|
 exact(Workspace.field _ _ _ _ _ 2 ty)]. }
 apply and_intro;[exact ib|apply and_intro].
 { pose proof(m _ (ctx 5))as fin;cbn [head_row typing snd nth rename_formula]in fin;rewrite prod_ren in fin.
   eapply transitivity;[|exact fin]. unfold prod,ap,sort.
   apply ArithmeticBinaryConstructors.binary_equal;[|apply eq_reflexivity].
   apply ArithmeticBinaryConstructors.binary_equal;[|apply symmetry;exact dom].
   apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticCallCongruence.pair_equal;try apply eq_reflexivity;apply symmetry;
     first[exact(L _ _ _ tags)|exact(R _ _ _ tags)]. }
 apply and_intro;[exact(m _ (right_equality _ _ _ _(ctx 3)(child_code _ CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8]5 ltac:(cbn;lia))))|].
 apply and_intro.
 - apply and_intro;[|apply and_intro].
   + pose proof(m _ (old 0 _ _ eq_refl))as d;rewrite fact_rename in d;eapply two_equal;[exact(L _ _ _ tags)|apply eq_reflexivity|exact d].
   + pose proof(m _ (old 1 _ _ eq_refl))as d;rewrite fact_rename in d;eapply two_equal;[exact(R _ _ _ tags)|apply eq_reflexivity|exact d].
   + pose proof(m _ (old 2 _ _ eq_refl))as d;rewrite fact_rename in d.
     eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(t 9);t 10;t 11]);[|exact d].
     exact(eq_reflexivity _ _,(eq_reflexivity _ _,(m _ (ctx 6),tt))).
 - apply and_intro.
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(t 0);TypingProgram.extend(t 1)(t 5);TypingProgram.extend(t 2)(t 9);t 8;t 6;t 7;t 10]);[|exact ty].
     repeat split;first[apply successor;exact(m _ (ctx 0))|change_telescope ltac:(first[exact(m _ (ctx 1))|exact dom|exact(m _ (ctx 2))|apply eq_reflexivity])|
 exact term|apply eq_reflexivity|exact tt].
   + eapply two_equal;[apply eq_reflexivity|exact(ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ form)|exact child].
Qed.
Lemma principal G e a T c (M:derives G(CertificateLabels.model(e 4)(e 5)))
 (label:derives G(CertificateLabels.row(e 4)(e 5)(node CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8])(HeadGrade.label e)))
 (ctx:forall j,derives G(Eq(nth j (snd(head_row intro_lam a)) Zero)(nth j[e 6;e 7;e 8;c;HeadGrade.subject e;T;e 9]Zero)))
 (P:derives G(typed(e 0)(e 1)(Succ(a 0))(TypingProgram.extend(a 1)(a 5))(TypingProgram.extend(a 2)(a 9))(a 8)(a 6)(a 7)(a 10)))
 (old:TypingViews.premises G(e 3)(Succ(e 2))(TypingProgram.original intro_lam a)):derives G(packet e c).
Proof.
 pose (data := principal_data G e a T c M label ctx P old).
 exact (put G e c (a 7) (a 9) (a 10) (a 8) (R _ _ _ (R _ _ _ data)) (L _ _ _ data)).
Qed.
Lemma step G e c T (M:derives G(models e))(I:derives G(past(both 1 schema)e c))
 (P:derives G(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)T(e 9)))
 (H:derives G(CertificateLabels.row(e 4)(e 5)c(HeadGrade.label e))):derives G(packet e c).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (L _ _ _ M) P).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a m F rec raw;pose proof(F 4)as S;cbn [head_row typing snd nth]in S;
 unfold HeadGrade.subject,lam in S;rewrite ArithmeticBinaryConstructors.binary_rename in S.
 1,2,3,5:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact S];discriminate.
 all:rewrite packet_ren;pose proof(m _ M)as mm;rewrite models_ren in mm;
 pose proof(m _ H)as hh;unfold CertificateLabels.row in hh;rewrite fact_rename in hh;cbn [map]in hh;rewrite HeadGrade.label_ren in hh;
 pose(hc:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _(F 3))(eq_reflexivity _ _) hh);pose(w:=act f e).
 - eapply(principal J w a(rn f T)(rn f c) (R _ _ _ mm)hc);[|exact(rec 0 _ _ eq_refl)|exact raw].
   intros [|[|[|[|[|[|[|idx]]]]]]];first[exact(F 0)|exact(F 1)|exact(F 2)|exact(F 3)|exact S|exact(F 5)|exact(F 6)|destruct idx;apply eq_reflexivity].
 - pose(lab:=LabelViews.conversion _ _ _ _ _ _ _ _ (R _ _ _ mm)hc).
   pose proof(m _ I)as ih;rewrite past_ren in ih.
   pose(lt:=right_equality _ _ _ _(F 3)(child_code J CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))).
   pose(call:=rec 0 _ _ eq_refl).
   pose proof(BoundedWalk.child J 1 schema true w(rn f c)(a 5)(fun _=>a 3)ih lt(fun _ _=>Workspace.field _ _ _ _ _ 5 call))as sub;rewrite matrix in sub.
   eapply(widen _ w _ _ lt);eapply imp_elim;[eapply imp_elim;[exact sub|]|exact lab].
   eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact call].
   repeat split;first[exact(F 0)|exact(F 1)|exact(F 2)|exact S|exact(F 6)|apply eq_reflexivity|exact tt].
Qed.
Lemma advance G e c b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof. rewrite matrix;rewrite models_sub in M;do 2 apply imp_intro;eapply step;
 [apply under,under;exact M|apply under,under;exact I|apply under,here|apply here]. Qed.
Theorem from_pair G e c T(M:derives G(models e))
 (P:derives G(paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)(HeadGrade.label e)T(e 9))):
 derives G(packet e c).
Proof.
 pose proof(BoundedWalk.all 1 schema(models Var)small advance G e ltac:(rewrite models_sub;exact M))as all.
 pose proof(all_elim _ _ c all)as at_c;rewrite prop_inst in at_c.
 pose proof(BoundedWalk.read G 1 schema true e c(fun _=>T)at_c(fun _ _=>Workspace.field _ _ _ _ _ 5(L _ _ _ P)))as row;rewrite matrix in row.
 exact(imp_elim _ _ _(imp_elim _ _ _ row(L _ _ _ P))(R _ _ _ P)).
Qed.
Definition params TV TH W R0 LV LH n D E g A b ca cb h:env:=fun i=>nth i[TV;TH;W;R0;LV;LH;n;D;E;g;A;b;ca;cb;h]Zero.
Theorem extract G TV TH W R0 LV LH n D E c A b ca cb h T g
 (M:derives G(TypingProgram.model TV R0(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (P:derives G(paired LV LH TV TH n D E c(lam A b)(lam(SubjectTags.grades ca cb)h)T g)):
 derives G(packet(params TV TH W R0 LV LH n D E g A b ca cb h)c).
Proof. exact(from_pair _ _ _ _ (and_intro _ _ _ M labels) P). Qed.
Print Assumptions open_packet.
Print Assumptions extract.
