(** The cap and the six-rule table share an original checker. The label
    and six-rule rows refer to the very same written proof number. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticRelativeHornSyntax
 ArithmeticPositiveClosureSyntax ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticPositiveMonotonicity
 ArithmeticStandardProgressSetup ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
From ManuscriptArithmeticPass Require DegreeProgram RawViews.
From ManuscriptFixedPass Require Resources.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction StoppedHead.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps PeakZero.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation env:=RoundLogic.env. Local Abbreviation mapped:=RoundLogic.mapped.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
(** Bank fields are raw width/model, typing width/model, label width/model,
    cap width/model. Parameters are depth, type and grade telescopes, type,
    grade and head bound. *)
Definition models (a:env):=And(RawViews.old(a 0)(a 1))
 (And(TypingProgram.model(a 2)(a 1)(Succ(a 0))(a 3))
 (And(CertificateLabels.model(a 4)(a 5))(DegreeCaps.table(a 6)(a 0)(a 1)(a 7)))).
Definition evidence (p a:env) q s h k:=And
 (CertificateLabels.paired(a 4)(a 5)(a 2)(a 3)(p 0)(p 1)(p 2)q s h(p 3)(p 4))
 (DegreeCaps.cap(a 6)(a 7)s h(p 5)k).
Definition small G (a:env)v:=forall i,i<8->derives G(Le(a i)v).
Definition widths G (a:env)v:=(derives G(Le(a 0)v)*derives G(Le(a 2)v)*
 derives G(Le(a 4)v)*derives G(Le(a 6)v))%type.
Lemma models_sub a f:subst_formula f(models a)=models(mapped(st f)a).
Proof. unfold models,TypingProgram.model,CertificateLabels.model,DegreeCaps.table;cbn [subst_formula];
 rewrite Resources.old_sub,!ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma evidence_sub p a q s h k f:subst_formula f(evidence p a q s h k)=evidence(mapped(st f)p)(mapped(st f)a)(st f q)(st f s)(st f h)(st f k).
Proof. unfold evidence,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,DegreeCaps.cap;
 cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma models_small a:bounded(models a).
Proof. apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[|apply bounded_and];apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded. Qed.
Lemma evidence_small p a q s h k:bounded(evidence p a q s h k).
Proof. apply bounded_and;[apply bounded_and|];apply fact_bounded. Qed.
Local Abbreviation least:=ArithmeticPositiveClosureSyntax.least.
Local Abbreviation op:=ArithmeticRelativeHornSyntax.operator.
Lemma copy_fact G P V W R S n m T U tag xs
 (vw:derives G(Le V W))(nm:derives G(Le n m))(inc:derives G(ArithmeticPositiveMonotonicity.included R S n))
 (src:derives G(least(op P(shift_term V)(shift_term R)(shift_term n))T(Succ V)))
 (dst:derives G(least(op P(shift_term W)(shift_term S)(shift_term m))U(Succ W)))
 (row:derives G(fact T(Succ V)tag xs)):derives G(fact U(Succ W)tag xs).
Proof. apply and_intro;[eapply transitive;[exact(and_left _ _ _ row)|apply ArithmeticSuccessorDeductions.successor_monotone,vw]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact(ArithmeticRelativeModelCarrier.included_models _ P _ _ _ _ _ _ _ _ vw nm inc src dst)|
 exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
Qed.
Lemma move G p a b q s h k (A:derives G(models a))(B:derives G(models b))
 (raw:derives G(Le(a 0)(b 0)))(six:derives G(Le(a 2)(b 2)))(lab:derives G(Le(a 4)(b 4)))(cap:derives G(Le(a 6)(b 6)))
 (E:derives G(evidence p a q s h k)):derives G(evidence p b q s h k).
Proof.
 pose(I:=ArithmeticModelCarrier.original_included _ _ _ _ _ raw (and_left _ _ _ A)(and_left _ _ _ B)).
 pose(N:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ raw).
 pose(a1:=and_right _ _ _ A);pose(b1:=and_right _ _ _ B);pose(a2:=and_right _ _ _ a1);pose(b2:=and_right _ _ _ b1).
 apply and_intro;[apply and_intro|].
 - eapply(copy_fact _ TypingProgram.program);[exact six|exact N|exact I|exact(and_left _ _ _ a1)|exact(and_left _ _ _ b1)|exact(and_left _ _ _ (and_left _ _ _ E))].
 - eapply(copy_fact _ CertificateLabels.program);[exact lab|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|
 exact(and_left _ _ _ a2)|exact(and_left _ _ _ b2)|exact(and_right _ _ _ (and_left _ _ _ E))].
 - eapply(copy_fact _ DegreeCaps.program);[exact cap|exact N|exact I|exact(and_right _ _ _ a2)|exact(and_right _ _ _ b2)|exact(and_right _ _ _ E)].
Qed.
Lemma move_pass G V H W R U H' W' R' d s h x y c (vr:derives G(Le V U))(wr:derives G(Le W W'))
 (old:derives G(RawViews.old W R))(fresh:derives G(RawViews.old W' R'))
 (src:derives G(DegreeProgram.table V W R H))(dst:derives G(DegreeProgram.table U W' R' H'))
 (P:derives G(DegreeProgram.pass V H d s h x y c)):derives G(DegreeProgram.pass U H' d s h x y c).
Proof. eapply(copy_fact _ DegreeProgram.program);[exact vr|apply ArithmeticSuccessorDeductions.successor_monotone,wr|
 exact(ArithmeticModelCarrier.original_included _ _ _ _ _ wr old fresh)|exact src|exact dst|exact P]. Qed.
Lemma stopped G p a q s h (M:derives G(models a))(E:derives G(evidence p a q s h Zero)):
 derives G(StoppedHead.stopped(a 2)(a 3)s).
Proof. eapply PeakZero.from_typing;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))|exact(and_left _ _ _ M)|
 exact(and_left _ _ _ (and_right _ _ _ M))|exact(and_right _ _ _ E)|exact(and_left _ _ _ (and_left _ _ _ E))]. Qed.
Print Assumptions move.
Print Assumptions move_pass.
