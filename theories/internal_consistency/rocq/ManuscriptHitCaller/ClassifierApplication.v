(** Open the operator classifier, substitute the actual argument into the
    selected codomain, then compact the resulting Code at the old width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require Import SeedRows SeedChoices SeedTyping.
From AgreementIntegration Require AgreementProductView.
From ManuscriptFixedSubstitute Require Endpoint.
From ManuscriptHitCaller Require ClassifierRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma cut G p n u B t x y(F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le t(base p)))
 (arg:derives G(erases(p 4)(p 6)n u x))(body:derives G(erases(p 4)(p 6)(Succ n)B y))
 (sub:derives G(fact(p 5)(Succ(p 4))Substitute[Zero;u;B;t])):derives G(made p n t).
Proof.
 pose(U:=p 4).
 eapply(ManuscriptFixedSubstitute.Endpoint.construct G U U(p 6)U(p 5)n Zero u x B y t _ (reflexive _ _)(reflexive _ _)
  (dst _ _ F)(six _ _ F)(zero _ _)arg body sub).
 intros J f P L z m raw joint _ _ code;rewrite made_ren.
 pose proof(m _ F)as h;rewrite funded_ren in h.
 exact(ClassifierRows.recover _ _ _ _ _ _ _ _ _ h(m _ d)(m _ s)raw joint code).
Qed.
Lemma project G p n u a b A B t cl x (F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le t(base p)))
 (op:derives G(erases(p 4)(p 6)n(prod a b A B)cl))(arg:derives G(erases(p 4)(p 6)n u x))
 (sub:derives G(fact(p 5)(Succ(p 4))Substitute[Zero;u;B;t])):derives G(made p n t).
Proof.
 eapply(AgreementProductView.open_product G _ _ _ _ _ _ _ _ _ _ _ (six _ _ F)op).
 intros J f v m view;rewrite made_ren.
 pose proof(m _ F)as h;rewrite funded_ren in h.
 pose proof(m _ arg)as operand;rewrite erases_ren in operand.
 pose proof(m _ sub)as actual;rewrite fact_rename in actual.
 eapply cut;[exact h|exact(m _ d)|exact(m _ s)|exact operand|
 exact(AgreementProductView.codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view)|exact actual].
Qed.
Theorem application G p n D E c u A i a b B t (F:derives G(funded p))
 (d:derives G(Le n(base p)))(s:derives G(Le t(base p)))(op:derives G(made p n(prod a b A B)))
 (arg:derives G(typed(p 0)(p 1)n D E c u A i))
 (sub:derives G(fact(p 2)(Succ(p 3))Substitute[Zero;u;B;t])):derives G(made p n t).
Proof.
 pose proof(SeedTyping.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (raw _ _ F)(src _ _ F)
  (dst _ _ F)(six _ _ F)(room _ _ F)arg)as witness.
 change(derives G(made p n u))in witness.
 pose proof(include_raw _ _ _ _ F sub)as actual;clear sub arg.
 select_seed witness ax ac. select_seed op bx bc.
 rewrite !AgreementProductView.product_ren in bc.
 eapply project;[exact F|exact d|exact s|exact bc|exact ac|exact actual].
Qed.
Print Assumptions application.
