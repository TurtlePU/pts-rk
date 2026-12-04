(** Publish the selected pair and the original classifier cut at a common
    raw/six/label width, retaining exactly the original two fired outputs. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
From ManuscriptRetainedRoot Require Cost Chosen.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation paired := CertificateLabels.paired.
Definition use G (a:env) d h Z := forall J f,TypingViews.moves G J f->forall U P H L T q,
 Receiver.worlds J U P H L->derives J(Computation.cut U P(rn f(a 11))(rn f(a 8))T)->
 le J q(Cost.limit(rn f d)(rn f h))->
 derives J(paired U L U H(rn f(a 0))(rn f(a 1))(rn f(a 2))q(rn f(a 13))(rn f(a 14))T(rn f(a 9)))->
 derives J(rename_formula f Z).
Lemma move G J f a d h Z (m:TypingViews.moves G J f)(go:use G a d h Z):
 use J(act f a)(rn f d)(rn f h)(rename_formula f Z).
Proof.
 intros I g mv U P H L T q recv cut cost rows.
 unfold mapped in cut,rows;rewrite !ArithmeticEquality.rename_term_comp in cut.
 rewrite !ArithmeticEquality.rename_term_comp in cost. rewrite !ArithmeticEquality.rename_term_comp in rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)
 U P H L T q recv cut cost rows).
Qed.
Lemma store G p (a:env) d h q Z (recv:Models.receiver G p)(cut:derives G(Layout.cut p(a 11)(a 8)(a 15)))
 (price:le G q(Cost.limit d h))(rows:derives G(paired(p 16)(p 17)(p 14)(p 15)(a 0)(a 1)(a 2)q(a 13)(a 14)(a 15)(a 9)))
 (go:use G a d h Z):derives G Z.
Proof.
 pose(z:=Receiver.seed(p 12)(p 14)(p 16));pose(fit:=Receiver.source G(p 12)(p 14)(p 16)).
 eapply(Receiver.allocate G z);intros J f mv P H L _ _ _ dst.
 pose proof(mv _ cut)as cls;unfold Layout.cut in cls;rewrite fact_rename in cls.
 pose proof(mv _ rows)as body;rewrite Result.pair_ren in body.
 pose(src:=Models.move _ _ _ _ _ _ _ _ _ mv recv);pose(bounds:=Receiver.move _ _ _ _ _ _ _ mv fit).
 apply(go J f mv (rn f z)P H L(rn f(a 15))(rn f q)dst).
 - exact(Receiver.raw_row _ _ _ _ _ _ _ _ _ _ _ _ _ src dst bounds cls).
 - exact(mv _ price).
 - exact(Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst bounds body).
Qed.
Theorem publish G p (a:env) d h Z (recv:Models.receiver G p)(cut:derives G(Layout.cut p(a 11)(a 8)(a 15)))
 (chosen:derives G(Chosen.at_key p(a 0)(a 1)(a 2)(a 13)(a 14)(a 15)(a 9)(Cost.limit d h)))
 (go:use G a d h Z):derives G Z.
Proof.
 eapply(Chosen.read _ _ _ _ _ _ _ _ _ _ _ chosen);intros J f mv q bound rows.
 pose proof(mv _ cut)as cls;unfold Layout.cut in cls;rewrite fact_rename in cls.
 exact(store J(act f p)(act f a)(rn f d)(rn f h)q _ (Models.move _ _ _ _ _ _ _ _ _ mv recv)
 cls bound rows(move _ _ _ _ _ _ _ mv go)).
Qed.
Print Assumptions publish.
