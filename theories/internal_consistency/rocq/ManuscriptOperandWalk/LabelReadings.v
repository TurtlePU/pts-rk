(** Recover the exact marked children of the same physical certificates
    and split the caller's actual Shift on the label wire. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticCallArguments.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptOperandWalk Require Import WalkCalls Parts Readings.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition lambda_fields(p a w v:env):=And(Eq(w 6)(lam(SubjectTags.grades(a 3)(a 4))(v 1)))
 (And(CertificateLabels.row(p 12)(p 13)(a 8)(v 0))(graph(p 6)(p 7)(Succ(w 1))(v 0)(v 1))).
Lemma lambda:reader intro_lam lambda_fields.
Proof.
 intros G p a w Z t use;pose(dm:=donor_labels(services(origin t))).
 eapply(LabelViews.lambda G _ _ (a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(w 4)_ dm(marks t)).
 intros J f m h child eq;pose(tt:=moved _ _ _ _ _ _ _ m t);pose(F:=funds(services(origin tt))).
 pose(sg:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ eq)(eq_reflexivity _ _)(labels tt)).
 eapply(Parts.split J LamNode _ _ _ _ h _ _ (shift_raw _ _(base _ _ F))sg).
 intros K g mg ann h' shape da dh;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite marks_ren in da;cbv beta iota zeta delta [mapped WalkState.bank Source.bank] in da,dh,shape;repeat rewrite rename_term_comp in da;repeat rewrite rename_term_comp in dh;repeat rewrite rename_term_comp in shape.
 pose proof(mg _ child)as c;unfold CertificateLabels.row in c;rewrite fact_rename in c;cbn[map rename_term]in c;rewrite !rename_term_comp in c.
 pose(t2:=moved _ _ _ _ _ _ _ mg tt);pose(sm:=shift_raw _ _(base _ _(funds(services(origin t2))))).
 pose proof(sm)as md;cbv beta iota zeta delta [mapped WalkState.bank Source.bank] in md;repeat rewrite rename_term_comp in md.
 pose(tag_eq:=Parts.tags _ _ _ _ _ _ _ md da).
 apply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)(fun i=>nth i[rn g h;h']Zero)).
 unfold lambda_fields;apply and_intro;[eapply transitivity;[exact shape|apply binary_equal;[exact tag_eq|apply eq_reflexivity]]|apply and_intro;[exact c|exact dh]].
Qed.
Definition app_fields(p a w v:env):=And(Eq(w 6)(ap(v 2)(v 3)))
 (And(CertificateLabels.row(p 12)(p 13)(a 9)(v 0))(And(CertificateLabels.row(p 12)(p 13)(a 10)(v 1))
 (And(graph(p 6)(p 7)(w 1)(v 0)(v 2))(graph(p 6)(p 7)(w 1)(v 1)(v 3))))).
Lemma application:reader elim_app app_fields.
Proof.
 intros G p a w Z t use;pose(dm:=donor_labels(services(origin t))).
 eapply(LabelViews.inspect G _ _ (TypingProgram.node CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10])(w 4)_ dm(marks t)).
 intros k J f v m C H kids;destruct k;rewrite LabelViews.code_ren in C;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose(codes:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ C).
 pose(l:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 6 codes eq_refl)(eq_reflexivity _ _)(kids 0 _ _ eq_refl)).
 pose(r:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 7 codes eq_refl)(eq_reflexivity _ _)(kids 1 _ _ eq_refl)).
 pose(tt:=moved _ _ _ _ _ _ _ m t);pose(F:=funds(services(origin tt))).
 pose(sg:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ H)(eq_reflexivity _ _)(labels tt)).
 eapply(Parts.split J AppNode _ _ _ (v 8)(v 9)_ _ (shift_raw _ _(base _ _ F))sg).
 intros K g mg f' u' shape df du;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)(fun i=>nth i[rn g(v 8);rn g(v 9);f';u']Zero)).
 unfold app_fields;cbv beta iota zeta delta [mapped WalkState.bank Source.bank] in shape,df,du;repeat rewrite rename_term_comp in shape;repeat rewrite rename_term_comp in df;repeat rewrite rename_term_comp in du.
 pose proof(mg _ l)as ml;pose proof(mg _ r)as mr;rewrite fact_rename in ml,mr;cbn[map nth rename_term]in ml,mr;rewrite !rename_term_comp in ml,mr.
 repeat first[exact shape|exact df|exact du|exact ml|exact mr|apply and_intro].
Qed.
Lemma lambda_natural:natural lambda_fields.
Proof. intros p a w v f;unfold lambda_fields,lam,CertificateLabels.row;cbn[rename_formula];rewrite binary_rename,marks_ren,fact_rename,graph_ren;reflexivity. Qed.
Lemma app_natural:natural app_fields.
Proof. intros p a w v f;unfold app_fields,ap,CertificateLabels.row;cbn[rename_formula];rewrite binary_rename,!fact_rename,!graph_ren;reflexivity. Qed.
