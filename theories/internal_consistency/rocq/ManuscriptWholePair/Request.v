(** The local quantifiers range over source wires, a particular measured
    formation, the transformed telescope, and a prescribed receiver. Register
    22 is the typing-phase digit at this physical key; it bounds the
    certificate returned to a caller even when the receiver is larger. *)
From Stdlib Require Import List Lia.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptSourceTyping Require Faithful PhysicalWrites.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassSize Require SourcePhases SourceSlots.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticTypedSourceTreeViews.
Import ListNotations ArithmeticEquality.ArithmeticEquality StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation mapv:=RoundLogic.mapped.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).

Definition source (t:env) tags c (v:env):=And(rr(t 20)(t 21)Tree[c;tj(v 0)(v 1)(v 2)(v 3)])
 (And(PhysicalOccurrence.occurs(t 20)(t 8)c)(SubjectTags.row(Storage.ceiling(t 0))tags c(v 4)(v 5))).
Definition choice (t:env) tags (v:env):=And
 (Faithful.formed(t 0)(t 1)tags(v 0)(v 1)(v 3)(v 11)(v 12)(v 9)(v 13)(v 10))
 (And(Depth.tree(t 18)(t 19)(v 12)(v 14))(Le(v 14)(t 8))).
Definition formation G t tags v (has:derives G(choice t tags v)):
 FormationChoice.selected G t tags(v 0)(v 1)(v 3)(v 9)(v 10):=
 FormationChoice.Select _ _ _ _ _ _ _ _ (v 12)(v 11)(v 13)(v 14)
 (and_left _ _ _ has)(and_left _ _ _(and_right _ _ _ has))(and_right _ _ _(and_right _ _ _ has)).
Definition prefix (t:env) tags(v:env):=And(rr(t 20)(t 21)Natural[v 0;v 6])
 (And(rr(v 17)(v 18)Children[v 6;v 7;v 8])
 (Contract.context t tags(t 20)(t 21)(v 15)(v 16)(v 17)(v 18)(v 0)(v 1)(v 7)(v 8))).
Definition banks(v:env):=And(model(v 15)(v 16)(Succ(v 15)))
 (And(TypingProgram.model(v 17)(v 16)(Succ(v 15))(v 18))(CertificateLabels.model(v 19)(v 20))).
Definition stage (t:env)c z:=ArithmeticBoundedDigits.digitF(t 14)(t 13)
 (SourcePhases.typing(SourcePhases.typing_base(t 15)(t 10)(t 8))(Succ c))z.
Definition funds (t:env)c(v:env):=And(stage t c(v 22))
 (And(Le(Storage.ceiling(t 0))(v 21))(And(Le(v 7)(v 21))(And(Le(v 8)(v 21))
 (And(Le(t 0)(v 15))(And(Le(PhysicalWrites.width(v 21))(v 22))
 (And(Le(v 22)(v 17))(Le(v 22)(v 19)))))))).
Definition inputs t tags c v:=And(source t tags c v)(And(choice t tags v)
 (And(prefix t tags v)(And(banks v)(funds t c v)))).
Definition pair (v:env) q:=CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)
 (v 6)(v 7)(v 8)q(v 4)(v 5)(v 9)(v 10).
Definition result(v:env):=BEx(v 22)(pair(act S v)(Var 0)).
Definition job t tags c v:=Imp(inputs t tags c v)(result v).

Lemma pair_sub v q f:subst_formula f(pair v q)=pair(mapv(st f)v)(st f q).
Proof. unfold pair,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma result_sub v f:subst_formula f(result v)=result(mapv(st f)v).
Proof. unfold result,BEx;cbn [subst_formula];rewrite pair_sub,ArithmeticDigitSubstitution.lift_shift.
 unfold pair,RoundLogic.mapped,act;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma put G v q (bound:derives G(Le q(v 22)))(row:derives G(pair v q)):derives G(result v).
Proof. apply(ex_intro _ _ q);unfold inst;cbn[subst_formula];rewrite pair_sub,instantiate_shift_term.
 unfold pair,RoundLogic.mapped,act;rewrite !instantiate_shift_term;exact(and_intro _ _ _ bound row). Qed.
Lemma read G v Z (got:derives G(result v))
 (use:forall J f,mv G J f->forall q,derives J(Le q(rename_term f(v 22)))->derives J(pair(act f v)q)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact got|]. eapply(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0));
 [eapply and_left|eapply and_right];apply here. Qed.

Lemma contract_sub t tags q R W P V K d C D E f:
 subst_formula f(Contract.context t tags q R W P V K d C D E)=
 Contract.context(mapv(st f)t)(st f tags)(st f q)(st f R)(st f W)(st f P)(st f V)(st f K)(st f d)(st f C)(st f D)(st f E).
Proof.
 unfold Contract.context,Contract.holds,Not;cbn[subst_formula];rewrite RoundLogic.locals_sub.
 unfold Contract.bound,Faithful.cap;cbn[subst_term];rewrite TagPackets.ceiling_sub.
 f_equal;unfold RoundLogic.locals;f_equal;apply RoundLogic.call_ext;intro i.
Qed.
Lemma banks_sub v f:subst_formula f(banks v)=banks(mapv(st f)v).
Proof.
 unfold banks;cbn[subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst.
 unfold TypingProgram.model,CertificateLabels.model;rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity.
Qed.
Lemma stage_sub t c z f:subst_formula f(stage t c z)=stage(mapv(st f)t)(st f c)(st f z).
Proof.
 unfold stage;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold SourcePhases.typing,SourcePhases.typing_base,SourcePhases.comparison,SourcePhases.compare_base,
 SourcePhases.twice,SourceSlots.source,SourceSlots.block,TraceWindow.source_levels.
 cbn[subst_term];rewrite !ArithmeticCallSyntax.numeral_subst;reflexivity.
Qed.
Lemma inputs_sub t tags c v f:subst_formula f(inputs t tags c v)=inputs(mapv(st f)t)(st f tags)(st f c)(mapv(st f)v).
Proof.
 unfold inputs,source,choice,prefix,funds,SubjectTags.row,Faithful.formed,Depth.tree,Depth.row;cbn[subst_formula].
 rewrite !fact_subst,PhysicalOccurrence.occurs_sub,!TagPackets.formula_sub,contract_sub,banks_sub,stage_sub.
 cbn[map subst_term];rewrite !ProductRows.tj_sub,ArithmeticTypedVariable.unary_subst,!TagPackets.ceiling_sub.
 unfold PhysicalWrites.width;rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma small t tags c v:bounded(job t tags c v).
Proof.
 unfold job,inputs,source,choice,prefix,banks,funds,result,pair,CertificateLabels.paired,
 GradeInduction.typed,CertificateLabels.row,Depth.tree,Depth.row,Faithful.formed,TagPackets.ready_formula,SubjectTags.row,Storage.paid,stage.
 repeat lazymatch goal with
 | |-bounded(And _ _) => apply bounded_and
 | |-bounded(Imp _ _) => apply bounded_imp
 | |-bounded(BEx _ _) => apply bounded_ex
 | |-bounded(Le _ _) => constructor
 | |-bounded(PhysicalOccurrence.occurs _ _ _) => apply PhysicalOccurrence.small
 | |-bounded(Contract.context _ _ _ _ _ _ _ _ _ _ _ _) => apply Contract.small
 | |-bounded(fact _ _ _ _) => apply fact_bounded
 | |-bounded(model _ _ _) => apply ArithmeticHornModelSubstitution.original_model_bounded
 | |-bounded(TypingProgram.model _ _ _ _) => apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded
 | |-bounded(CertificateLabels.model _ _) => apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded
 | |-bounded(ArithmeticBoundedDigits.digitF _ _ _ _) => apply ArithmeticBoundedDigits.digit_bounded
 end.
 all:constructor.
Qed.
Print Assumptions small.
Print Assumptions read.
