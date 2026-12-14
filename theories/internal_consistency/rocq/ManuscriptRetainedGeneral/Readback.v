(** The three physical rows are read at one width. The proof-number bound
    is the bound on the witnesses of the internal walk. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition price d h := Double.ceiling(ManuscriptRetainedBudget.Budget.height(Double.score d h)h).
Definition use G (a:env) d h Z := forall J f,TypingViews.moves G J f->forall U P H L T q,
 Receiver.worlds J U P H L->derives J(Computation.cut U P(rn f(a 11))(rn f(a 8))T)->
 derives J(Le q(price(rn f d)(rn f h)))->
 derives J(CertificateLabels.paired U L U H(rn f(a 0))(rn f(a 1))(rn f(a 2))q
   (rn f(a 13))(rn f(a 14))T(rn f(a 9)))->derives J(rename_formula f Z).
Lemma move G J f a d h Z (m:TypingViews.moves G J f)(go:use G a d h Z):
 use J(act f a)(rn f d)(rn f h)(rename_formula f Z).
Proof.
 intros I g mv U P H L T q recv cut cost rows.
 unfold mapped in cut,rows;rewrite !ArithmeticEquality.rename_term_comp in cut.
 rewrite !ArithmeticEquality.rename_term_comp in cost. rewrite !ArithmeticEquality.rename_term_comp in rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)
 U P H L T q recv cut cost rows).
Qed.

Theorem publish G p (a:env) d h Z (recv:Models.receiver G p)(cut:derives G(Layout.cut p(a 11)(a 8)(a 15)))
 (chosen:derives G(Step.selected p(Layout.coords a)(Layout.request p a)(Double.score d h)h))
 (go:use G a d h Z):derives G Z.
Proof.
 pose(z:=Receiver.seed(p 12)(p 14)(p 16));pose(fit:=Receiver.source G(p 12)(p 14)(p 16)).
 eapply(Step.read _ _ _ _ _ _ _ chosen);intros J f m q row bound.
 pose proof(m _ cut)as cls;unfold Layout.cut in cls;rewrite fact_rename in cls.
 pose(src:=Models.move _ _ _ _ _ _ _ _ _ m recv);pose(bounds:=Receiver.move _ _ _ _ _ _ _ m fit).
 eapply(Receiver.allocate J(rn f z));intros I g mv P H L _ _ _ dst.
 pose proof(mv _ cls)as family;rewrite fact_rename in family.
 unfold Step.pair in row;pose proof(mv _ row)as rr;rewrite Result.pair_ren in rr.
 pose(inc:=Models.move _ _ _ _ _ _ _ _ _ mv src);pose(room:=Receiver.move _ _ _ _ _ _ _ mv bounds).
 eapply(move _ _ _ _ _ _ _ m go I g mv _ P H L _ (rn g q) dst).
 - exact(Receiver.raw_row _ _ _ _ _ _ _ _ _ _ _ _ _ inc dst room family).
 - exact(mv _ bound).
 - exact(Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inc dst room rr).
Qed.
Print Assumptions publish.
