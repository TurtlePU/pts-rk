(** The lambda body supplies two different facts. Its well-formed extended
    context yields the domain erasure and its induction row yields the
    classifier erasure at the successor depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require Import SeedRows SeedChoices SeedProduct SeedConstructors SeedTyping.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementProductView.
From ManuscriptHitCaller Require ClassifierRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma assemble G p n a b A B i j x y (F:derives G(funded p))
 (d:derives G(Le n(base p)))(s:derives G(Le(prod a b A B)(base p)))
 (ca:derives G(erases(p 4)(p 6)n A x))(cb:derives G(erases(p 4)(p 6)(Succ n)B y))
 (ni:derives G(fact(p 5)(Succ(p 4))Natural[a;i]))(nj:derives G(fact(p 5)(Succ(p 4))Natural[b;j])):
 derives G(made p n(prod a b A B)).
Proof.
 pose(U:=p 4);pose(W:=capacity(Add U U)).
 eapply(Donor.aux G W);intros J f m P H rr ss;rewrite made_ren,AgreementProductView.product_ren.
 pose(q:=fun k=>nth k[rn f U;rn f(p 6);rn f(p 5);rn f U;rn f W;P;H]Zero).
 pose proof(m _ F)as h;rewrite funded_ren in h.
 assert(pay:derives J(Le(capacity(base q))(q 4))).
 { change(derives J(Le(capacity(Add(rn f U)(rn f U)))(rn f W))).
   unfold W,capacity,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 pose(tmp:=and_intro _ _ _ (six _ _ h)(and_intro _ _ _ (dst _ _ h)(and_intro _ _ _ rr(and_intro _ _ _ ss pay))):derives J(funded q)).
 pose proof(m _ ca)as c1;pose proof(m _ cb)as c2;rewrite erases_ren in c1,c2.
 pose proof(m _ ni)as n1;pose proof(m _ nj)as n2;rewrite fact_rename in n1,n2.
 pose proof(m _ s)as full;cbn [rename_formula]in full;rewrite AgreementProductView.product_ren in full.
 pose(small:=transitive _ _ _ _(available _ _ 0 ltac:(lia) h)(six_base J q)).
 pose(got:=SeedProduct.product _ q _ _ _ _ _ _ _ _ _ tmp (transitive _ _ _ _(m _ d)small)
  (transitive _ _ _ _ full small)c1 c2 n1 n2).
 eapply(SeedTyping.read _ _ _ _ _ got);intros I g l z _ code;rewrite made_ren,AgreementProductView.product_ren.
 pose proof(l _ h)as fixed0;rewrite funded_ren in fixed0.
 pose proof(l _ rr)as r;rewrite model_rename in r;pose proof(l _ ss)as si;rewrite model_ren in si.
 pose proof(l _ full)as bound;cbn [rename_formula]in bound;rewrite AgreementProductView.product_ren in bound.
 rewrite AgreementProductView.product_ren in code.
 exact(ClassifierRows.recover _ _ _ _ _ _ _ _ _ fixed0(l _ (m _ d))bound r si code).
Qed.
Theorem abstraction G p n D E a b A B i j c t (F:derives G(funded p))
 (d:derives G(Le n(base p)))(s:derives G(Le(prod a b A B)(base p)))(da:derives G(Le A(base p)))
 (body:derives G(typed(p 0)(p 1)(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)c t B j))
 (codomain:derives G(made p(Succ n)B))
 (ni:derives G(fact(p 2)(Succ(p 3))Natural[a;i]))(nj:derives G(fact(p 2)(Succ(p 3))Natural[b;j])):
 derives G(made p n(prod a b A B)).
Proof.
 pose proof(SeedConstructors.domain _ _ _ _ _ _ _ _ _ _ _ F d da body)as domain.
 pose proof(include_raw _ _ _ _ F ni)as n1;pose proof(include_raw _ _ _ _ F nj)as n2.
 clear body ni nj.
 select_seed domain ax ac. select_seed codomain bx bc.
 rewrite !AgreementProductView.product_ren in s |- *.
 eapply assemble;[exact F|exact d|exact s|exact ac|exact bc|exact n1|exact n2].
Qed.
Print Assumptions abstraction.
