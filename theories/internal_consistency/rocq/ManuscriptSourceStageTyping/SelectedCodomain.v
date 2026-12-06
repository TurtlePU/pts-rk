(** The projection may return fresh field erasures. Relate them to two
    already selected body erasures in the six table and keep its actual
    signed certificate at successor depth. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunction ErasureFunctionViews.
From AgreementIntegration Require AgreementProductFields AgreementProductPacket AgreementOpeningFrame AgreementProjectedRows.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation code V H n t y:=(fact H(Succ V)Code[n;t;y]).
Lemma endpoints G V H z n s t x y (E:derives G(Sites.answer V H z n s t))
 (left:derives G(Eq s x))(right:derives G(Eq t y)):derives G(Sites.answer V H z n x y).
Proof. eapply Sites.take;[exact E|];intros J f p m bound row;rewrite Sites.answer_ren.
 eapply Sites.put;[exact bound|]. eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|exact(m _ left)|exact(m _ right)|exact row].
Qed.
Theorem from_fields G V H W R I P J K n A B C D s t
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (left:derives G(code V H(Succ n)B s))(right:derives G(code V H(Succ n)D t))
 (fields:derives G(AgreementProductPacket.fields V H I P J K n A B C D)):
 derives G(Sites.answer J K J(Succ n)s t).
Proof.
 unfold AgreementProductPacket.fields in fields.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact fields].
 match goal with |-derives (?F::?G0) _=>
  pose(m:=fun X (h:derives G X)=>under _ F _ (ArithmeticBoundedQuantifierBlocks.push 4 V G X h));
  pose(row:=here G0 F) end.
 pose proof(m _ raw)as old;unfold ArithmeticQuantifierBlocks.raise in old;rewrite model_rename in old.
 pose proof(m _ six)as tab;unfold ArithmeticQuantifierBlocks.raise in tab;rewrite TypingViews.model_ren in tab.
 pose proof(m _ left)as l;pose proof(m _ right)as r;unfold ArithmeticQuantifierBlocks.raise in l,r;rewrite fact_rename in l,r.
 pose(bodies:=and_right _ _ _(and_right _ _ _ row)).
 pose(b1:=and_left _ _ _ bodies). pose(b2:=and_left _ _ _(and_right _ _ _ bodies)).
 pose(path:=and_right _ _ _(and_right _ _ _(and_right _ _ _ bodies))).
 unfold ArithmeticQuantifierBlocks.raise;rewrite Sites.answer_ren.
 eapply endpoints;[exact path| |].
 - eapply ErasureFunction.unique;[exact tab|exact old|exact b1|exact l].
 - eapply ErasureFunction.unique;[exact tab|exact old|exact b2|exact r].
Qed.
Theorem project G p q n a b c d A B C D L U s t path
 (models:AgreementProjectedRows.supply G p)(opening:AgreementOpeningFrame.opening G p q)
 (left:derives G(code(p 0)(p 1)n(TypingProgram.prod a b A B)L))
 (right:derives G(code(p 0)(p 1)n(TypingProgram.prod c d C D)U))
 (eqs:derives G(Sites.signed(p 0)(p 1)n path L U))
 (body1:derives G(code(p 0)(p 1)(Succ n)B s))(body2:derives G(code(p 0)(p 1)(Succ n)D t)):
 derives G(Sites.answer(q 13)(q 14)(q 13)(Succ n)s t).
Proof.
 pose(F:=AgreementProductFields.product_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ models opening left right eqs).
 exact(from_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (AgreementProjectedRows.original _ _ models)
 (AgreementProjectedRows.source _ _ models)body1 body2(and_right _ _ _(and_right _ _ _ F))).
Qed.
Print Assumptions project.
