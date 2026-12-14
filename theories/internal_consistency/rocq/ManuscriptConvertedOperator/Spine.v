(** Extract a literal paired body certificate through any number of final
    six-rule conversions. The body code is strictly below the original
    physical proof. No receiving-table allocation is required. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Import Path.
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

Lemma conversion G e c parent old new final t l r
 (M:derives G(resources e))(Q:derives G(packet e c old))
 (key:derives G(Eq(node CConversion[old;new;c;t])parent))(pb:derives G(Le parent(e 0)))
 (a:derives G(fact(e 1)(Succ(e 0))Code[e 6;old;l]))(b:derives G(fact(e 1)(Succ(e 0))Code[e 6;final;r]))
 (edge:derives G(fact(e 1)(Succ(e 0))Tree[e 6;t;l;r])):derives G(packet e parent final).
Proof.
 eapply(Path.read _ _ _ _ _ Q);intros J f m v bs row;rewrite packet_ren.
 pose proof(m _ M)as mm;rewrite resources_ren in mm.
 pose proof(m _ key)as code;cbn [rename_formula]in code;unfold node in code;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename in code.
 pose proof(m _ a)as aa;pose proof(m _ b)as bb;pose proof(m _ edge)as ee;
 rewrite fact_rename in aa,bb,ee.
 exact(append J (act f e)(rn f c)(rn f parent)(rn f old)(rn f new)(rn f final)(rn f t)
 (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(rn f l)(rn f r) mm row(bs 1 ltac:(lia))(bs 4 ltac:(lia))(bs 6 ltac:(lia))
 code (m _ pb) aa bb ee).
Qed.
Lemma packet_sub e c T f:subst_formula f(packet e c T)=packet(fun n=>subst_term f(e n))(subst_term f c)(subst_term f T).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Definition task e c T:=Imp(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)T(e 9))
 (Imp(CertificateLabels.row(e 4)(e 5)c(HeadGrade.label e))(packet e c T)).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma matrix b e c v:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,typed,CertificateLabels.row,HeadGrade.subject,HeadGrade.label,lam,SubjectTags.grades;cbn [subst_formula];
 rewrite !fact_subst,packet_sub;cbn [map];rewrite !ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticTypedVariable.unary_subst;
 reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply RoundLogic.locals_bounded]].
 unfold template,stored,evidence,origin,Body.stored,numbers,paired;repeat first[apply bounded_or|apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma step G e c T (M:derives G(resources e))(I:derives G(past(both 1 schema)e c))
 (P:derives G(typed(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)T(e 9)))
 (H:derives G(CertificateLabels.row(e 4)(e 5)c(HeadGrade.label e))):derives G(packet e c T).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (L _ _ _(L _ _ _ M)) P).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a m F rec raw;pose proof(F 4)as S;cbn [head_row typing snd nth]in S;
 unfold HeadGrade.subject,lam in S;rewrite ArithmeticBinaryConstructors.binary_rename in S.
 1,2,3,5:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact S];discriminate.
 all:rewrite packet_ren;pose proof(m _ M)as mm;rewrite resources_ren in mm;
 pose proof(m _ H)as hh;unfold CertificateLabels.row in hh;rewrite fact_rename in hh;cbn [map]in hh;rewrite HeadGrade.label_ren in hh;
 pose(hc:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _(F 3))(eq_reflexivity _ _) hh);pose(w:=act f e).
 - assert(ctx:forall j,derives J(Eq(nth j(snd(head_row intro_lam a))Zero)
      (nth j[w 6;w 7;w 8;rn f c;HeadGrade.subject w;rn f T;w 9]Zero))).
   { intros [|[|[|[|[|[|[|idx]]]]]]];first[exact(F 0)|exact(F 1)|exact(F 2)|exact(F 3)|exact S|exact(F 5)|exact(F 6)|destruct idx;apply eq_reflexivity]. }
   pose(data:=Body.principal_data J w a(rn f T)(rn f c)(R _ _ _(L _ _ _ mm))hc ctx(rec 0 _ _ eq_refl)raw).
   exact(put J w _ _ _ _ _ _ Zero Zero Zero(R _ _ _(R _ _ _ data))(L _ _ _ data)(zero _ _)(zero _ _)(zero _ _)
        (or_left _ _ _(L _ _ _(R _ _ _ data))) (or_left _ _ _(L _ _ _(R _ _ _ data)))).
 - pose(lab:=LabelViews.conversion _ _ _ _ _ _ _ _ (R _ _ _(L _ _ _ mm))hc).
   pose proof(m _ I)as ih;rewrite past_ren in ih.
   pose(lt:=right_equality _ _ _ _(F 3)(child_code J CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))).
   pose(call:=rec 0 _ _ eq_refl).
   pose proof(BoundedWalk.child J 1 schema true w(rn f c)(a 5)(fun _=>a 3)ih lt(fun _ _=>Workspace.field _ _ _ _ _ 5 call))as sub;rewrite matrix in sub.
   assert(prev:derives J(packet w(a 5)(a 3))).
   { eapply imp_elim;[eapply imp_elim;[exact sub|]|exact lab].
     eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact call].
     repeat split;first[exact(F 0)|exact(F 1)|exact(F 2)|exact S|exact(F 6)|apply eq_reflexivity|exact tt]. }
   eapply(conversion J w (a 5)(rn f c)(a 3)(a 4)(rn f T)(a 6)(a 9)(a 10)mm prev(F 3)).
   + exact(m _ (Workspace.field _ _ _ _ _ 3 P)).
   + eapply ArithmeticCallArguments.three_equal;[exact(F 0)|apply eq_reflexivity|apply eq_reflexivity|exact(rec 1 _ _ eq_refl)].
   + eapply ArithmeticCallArguments.three_equal;[exact(F 0)|exact(F 5)|apply eq_reflexivity|exact(rec 2 _ _ eq_refl)].
   + eapply ArithmeticCallArguments.four_equal;[exact(F 0)|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(rec 3 _ _ eq_refl)].
Qed.
Lemma advance G e c b (M:derives G(subst_formula e(resources Var)))(I:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof. rewrite matrix;rewrite resources_sub in M;do 2 apply imp_intro;eapply step;
 [apply under,under;exact M|apply under,under;exact I|apply under,here|apply here]. Qed.
Theorem from_pair G e c T(M:derives G(resources e))
 (P:derives G(paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)c(HeadGrade.subject e)(HeadGrade.label e)T(e 9))):
 derives G(packet e c T).
Proof.
 pose proof(BoundedWalk.all 1 schema(resources Var)small advance G e ltac:(rewrite resources_sub;exact M))as all.
 pose proof(all_elim _ _ c all)as at_c;rewrite prop_inst in at_c.
 pose proof(BoundedWalk.read G 1 schema true e c(fun _=>T)at_c(fun _ _=>Workspace.field _ _ _ _ _ 5(L _ _ _ P)))as row;rewrite matrix in row.
 exact(imp_elim _ _ _(imp_elim _ _ _ row(L _ _ _ P))(R _ _ _ P)).
Qed.
Print Assumptions from_pair.

(** Project in a receiver sized from the current proof and caller classifier.
    The original model width may exceed both. *)
Theorem at_bound G e key T z Z (M:derives G(resources e))
 (P:derives G(paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)key(HeadGrade.subject e)(HeadGrade.label e)T(e 9)))
 (key_fits:derives G(Le key z))(caller_fits:derives G(Le T z))
 (use:forall J f,TypingViews.moves G J f->forall B i j k x y q,
  derives J(Body.stored(act f e)(rn f key)B i j k)->
  derives J(Le(principal(act f e)B)(rn f z))->
  derives J(evidence(act f e)(rn f key)B(rn f T)x y q)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Path.read _ _ _ _ _ (from_pair _ _ _ _ M P)).
 intros J f mv w bounds packet.
 apply(use J f mv(w 0)(w 1)(w 2)(w 3)(w 4)(w 5)(w 6)(L _ _ _ packet)).
 - eapply(GradeDispatch.either _ _ _ _ (R _ _ _(R _ _ _ packet)));intros K lift h.
   + eapply left_equality;[apply symmetry;exact h|exact(lift _ (mv _ caller_fits))].
   + eapply transitive;[exact h|exact(lift _ (mv _ key_fits))].
 - exact(L _ _ _(R _ _ _ packet)).
Qed.
Print Assumptions at_bound.
