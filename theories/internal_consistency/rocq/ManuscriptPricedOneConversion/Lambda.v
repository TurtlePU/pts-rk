(** Read the body family and certificate at slots four and five of the
    literal abstraction. Both identities refer to the same typing row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticEquality ArithmeticCallArguments.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPositiveDescent Require HeadGrade.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Definition key ca cb A b B k:=node CAbstraction[ca;cb;A;b;B;k].
Definition pair e q T:=CertificateLabels.paired(e 4)(e 5)(e 0)(e 1)(e 6)(e 7)(e 8)q(HeadGrade.subject e)(HeadGrade.label e)T(e 9).
Lemma key_ren ca cb A b B k f:rn f(key ca cb A b B k)=key(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k).
Proof. apply(LabelViews.code_ren CAbstraction[ca;cb;A;b;B;k]f). Qed.
Lemma subject_ren e f:rn f(HeadGrade.subject e)=HeadGrade.subject(act f e).
Proof. unfold HeadGrade.subject,lam;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma stored_at G e c parent B B' i j k k' (st:derives G(Body.stored e c B i j k))
 (up:derives G(Le c parent))(family:derives G(Eq B B'))(code:derives G(Eq k k')):
 derives G(Body.stored e parent B' i j k').
Proof.
 pose(rem:=and_right _ _ _ st);pose(p:=and_right _ _ _ rem).
 apply and_intro;[eapply left_equality;[apply successor,code|eapply transitive;[exact(and_left _ _ _ st)|exact up]]|].
 apply and_intro;[exact(and_left _ _ _ rem)|];apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ p)].
   repeat split;first[exact code|exact family|apply eq_reflexivity|exact tt].
 - eapply two_equal;[exact code|apply eq_reflexivity|exact(and_right _ _ _ p)].
Qed.
Theorem open_key G e ca cb A b B k T parent Z
 (M:derives G(Body.models e))(p:derives G(pair e(key ca cb A b B k)T))
 (up:derives G(Le(key ca cb A b B k)parent))
 (use:forall J f,moves G J f->forall i j,
 derives J(Body.stored(act f e)(rn f parent)(rn f B)i j(rn f k))->
 derives J(Eq(Path.principal(act f e)(rn f B))(rn f T))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(P:=and_left _ _ _ p);pose(H:=and_right _ _ _ p).
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (and_left _ _ _ M)P).
 intros op ok;destruct op;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a m F rec raw;pose proof(F 3)as C;cbn [head_row typing snd nth map]in C;rewrite key_ren in C.
 1-3,5,6:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate.
 pose(sv:=act f e);pose(q:=key(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)).
 pose(codes_eq:=ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ C).
 pose(BB:=LabelViews.component _ _ _ 4 codes_eq eq_refl);pose(KK:=LabelViews.component _ _ _ 5 codes_eq eq_refl).
 pose proof(m _ M)as mm;rewrite Body.models_ren in mm.
 pose proof(m _ H)as hh;unfold CertificateLabels.row in hh;rewrite fact_rename in hh;cbn [map]in hh;rewrite key_ren,HeadGrade.label_ren in hh.
 pose(hc:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ C)(eq_reflexivity _ _)hh).
 pose proof(F 4)as ss;cbn [head_row typing nth snd map]in ss;rewrite subject_ren in ss.
 assert(ctx:forall j,derives J(Eq(nth j(snd(head_row intro_lam a))Zero)
  (nth j[sv 6;sv 7;sv 8;q;HeadGrade.subject sv;rn f T;sv 9]Zero))).
 { intros [|[|[|[|[|[|[|idx]]]]]]];first[exact(F 0)|exact(F 1)|exact(F 2)|exact C|
   exact ss|exact(F 5)|exact(F 6)|destruct idx;apply eq_reflexivity]. }
 pose(info:=Body.principal_data J sv a(rn f T)q(and_right _ _ _ mm)hc ctx(rec 0 _ _ eq_refl)raw).
 pose(bits:=and_right _ _ _ info).
 apply(use _ _ m (a 9)(a 10)).
 - pose proof(m _ up)as step;cbn [rename_formula]in step;rewrite key_ren in step.
   exact(stored_at _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ bits)step BB KK).
 - eapply transitivity;[|exact(and_left _ _ _ bits)]. apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact BB].
Qed.
Print Assumptions open_key.
