(** Both output facts are witnessed by the same numeral in the final joint
    receiver. All auxiliary raw and six models are allocated internally. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticDomainSyntax ArithmeticEquality ArithmeticSourceStageSelection ArithmeticLogicalDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Answer AnswerViews Frame Geometry.
From ManuscriptErasureSubstitute Require Induction Receiver.
From ManuscriptFixedSubstitute Require Import Provider Prices Receiver Allocate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.

Theorem in_tables G z V H W R q n k u w t a t'
 (v:derives G(Le V z))(r:derives G(Le W z))(tables:Receiver.tables G z V H W R q)
 (kn:derives G(Le k n))(operand:derives G(erases V H n u w))(body:derives G(erases V H(Succ n)t a))
 (full:derives G(sub W R k u t t')):
 derives G(result(it answer z)(q 0)(it six z)(q 1)n k w a t').
Proof.
 pose(e:=layout z V H W R q);pose(F:=Receiver.funded _ _ _ _ _ _ _ v r tables).
 eapply(ManuscriptErasureSubstitute.Induction.walk Provider.predicate(Provider.funding Var)Provider.small Provider.provider G e n k u w t a t');
 [exact(and_left _ _ _ F)|rewrite Provider.funding_sub;exact F|exact kn|exact(Provider.start G e n k u w F operand)|exact body|exact full].
Qed.

Theorem construct G z V H W R n k u w t a t' Z
 (v:derives G(Le V z))(r:derives G(Le W z))(raw0:derives G(model W R(Succ W)))
 (source:derives G(TypingProgram.model V R(Succ W)H))(kn:derives G(Le k n))
 (operand:derives G(erases V H n u w))(body:derives G(erases V H(Succ n)t a))(full:derives G(sub W R k u t t'))
 (use:forall J f P L y,moves G J f->derives J(model(it raw(rn f z))P(Succ(it raw(rn f z))))->
 derives J(TypingProgram.model(it six(rn f z))P(Succ(it raw(rn f z)))L)->
 derives J(Le y(it answer(rn f z)))->derives J(sub(it raw(rn f z))P(rn f k)(rn f w)(rn f a)y)->
 derives J(erases(it six(rn f z))L(rn f n)(rn f t')y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocate.with_tables G z V H W R Z raw0 source);intros J f q mv bank sizes.
 pose proof(mv _ operand)as o;pose proof(mv _ body)as b;rewrite erases_ren in o,b.
 pose proof(mv _ full)as s;rewrite sub_ren in s.
 pose(found:=in_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mv _ v)(mv _ r)bank(mv _ kn)o b s).
 eapply(ManuscriptErasureSubstitute.Receiver.at_cut J (it answer(rn f z))(q 0)(it six(rn f z))(q 1)
  (it raw(rn f z))(q 5)_ _ _ _ _ _ (Receiver.answer_raw _ _ _ _ _ _ _ bank)(Receiver.output_raw _ _ _ _ _ _ _ bank)
  (ArithmeticTermTowerBounds.height_monotone answer raw ltac:(vm_compute;lia)_ _)found).
 intros I g y mg small row c;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ (Receiver.output_raw _ _ _ _ _ _ _ bank))as md;rewrite model_rename in md.
 pose proof(mg _ (Receiver.output_six _ _ _ _ _ _ _ bank))as si;rewrite model_ren in si.
 cbn[rename_term]in md,si.
 all:repeat match goal with
 |h:context[rn _ (it _ _)]|-_=>rewrite ArithmeticTermTowerBounds.iterate_rename in h
 |h:context[rn _ (rn _ _)]|-_=>rewrite ArithmeticEquality.rename_term_comp in h
 end.
 apply(use I (fun j=>g(f j))(rn g(q 5))(rn g(q 1))y (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg) md si small row c).
Qed.
Print Assumptions in_tables.
Print Assumptions construct.
