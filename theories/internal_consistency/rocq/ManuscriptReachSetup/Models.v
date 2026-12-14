(** Move original rows by inclusion between the actual models. Typing and
    labels retain one proof number while each table has its own width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticModelCarrier ArithmeticStandardProgressSetup ArithmeticSuccessorDeductions ArithmeticEquality
 ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Bank Supply.
From ManuscriptFixedPass Require Allocation.
From ManuscriptOperandWeakening Require Result Conversion.
From ManuscriptReachSetup Require Source.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G x y:=(derives G(Le x y)).
Record models G W R V H L K : Type := {
 raw:derives G(RawViews.old W R);
 six:derives G(TypingProgram.model V R(Succ W)H);
 labels:derives G(CertificateLabels.model L K)
}.
Arguments raw {_ _ _ _ _ _ _}. Arguments six {_ _ _ _ _ _ _}. Arguments labels {_ _ _ _ _ _ _}.
Lemma move G J f W R V H L K (m:TypingViews.moves G J f)(s:models G W R V H L K):
 models J(rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K).
Proof.
 constructor.
 - pose proof(m _ (raw s))as h;rewrite Allocation.old_ren in h;exact h.
 - pose proof(m _ (six s))as h;rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ (labels s))as h;rewrite Conversion.labels_ren in h;exact h.
Qed.
Definition row V H L K (x:env):=CertificateLabels.paired L K V H
 (x 0)(x 1)(x 2)(x 3)(x 4)(x 5)(x 6)(x 7).
Lemma move_row G J f V H L K x (m:TypingViews.moves G J f)(old:derives G(row V H L K x)):
 derives J(row(rn f V)(rn f H)(rn f L)(rn f K)(mapped(rn f)x)).
Proof. pose proof(m _ old)as h;unfold row in h;rewrite Result.pair_ren in h;exact h. Qed.
Lemma copy G W R V H L K U P X T Y N x
 (src:models G W R V H L K)(dst:models G U P X T Y N)
 (w:le G W U)(v:le G V X)(l:le G L Y)(h:derives G(row V H L K x)):
 derives G(row X T Y N x).
Proof.
 apply and_intro.
 - eapply(Bank.copy_fact G TypingProgram.program);[exact v|apply ArithmeticSuccessorDeductions.successor_monotone,w|
  exact(ArithmeticModelCarrier.original_included _ _ _ _ _ w(raw src)(raw dst))|exact(six src)|exact(six dst)|exact(and_left _ _ _ h)].
 - eapply(Bank.copy_fact G CertificateLabels.program);[exact l|apply reflexive|
  apply ArithmeticStandardProgressSetup.included_identity|exact(labels src)|exact(labels dst)|exact(and_right _ _ _ h)].
Qed.
Definition source G (p:env):=models G(p 3)(p 2)(p 0)(p 1)(p 18)(p 19).
Definition receiver G (p:env):=models G(p 12)(p 13)(p 14)(p 15)(p 16)(p 17).
Lemma allocate G B Z (use:forall J f,TypingViews.moves G J f->forall P H K,
 le J P(Supply.price(Source.wide(rn f B)))->le J H(Supply.price(rn f B))->le J K(Supply.price(rn f B))->
 models J(Source.wide(rn f B))P(rn f B)H(rn f B)K->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.labels G B Zero Zero);intros J f m K kb label.
 eapply(Source.tables J(rn f B));intros I g l P H pb hb raw0 six0.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)P H(rn g K));
 rewrite <-(rename_term_comp B g f).
 - exact pb.
 - exact hb.
 - exact(l _ kb).
 - constructor;[exact raw0|exact six0|].
   change(derives J(CertificateLabels.model(rn f B)K))in label.
   pose proof(l _ label)as h;rewrite Conversion.labels_ren in h;exact h.
Qed.
Print Assumptions copy.
Print Assumptions allocate.
