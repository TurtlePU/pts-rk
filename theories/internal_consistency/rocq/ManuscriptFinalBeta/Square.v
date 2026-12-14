(** The full tagged substitution may live in the observer's private raw
    checker. It need not fit the compact donor or the signed receiver. *)
From Stdlib Require Import List.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasedCutAgreement Require Agreement.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallArguments ArithmeticModelCarrier ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation rn:=rename_term.
Theorem agree G F O W R V H U P n u b y w a r l
 (observer:derives G(raw F O))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (dest:derives G(raw U P))(full:derives G(row F O Substitute[Zero;u;b;y]))
 (arg:derives G(row V H Code[n;u;w]))(body:derives G(row V H Code[Succ n;b;a]))
 (result:derives G(row V H Code[n;y;r]))(candidate:derives G(row U P Substitute[Zero;w;a;l])):
 derives G(Eq l r).
Proof.
 pose(z:=Add F(Add W V)).
 pose(fo:=ArithmeticAdditionCancellation.extend_right G F(Add W V)).
 pose(both:=ArithmeticDigitBounds.extend_left G F(Add W V)).
 pose(wr:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G W V)both).
 pose(vr:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G W V)both).
 eapply(Donor.aux G z);intros J f m Q K raw' six'.
 pose proof(m _ observer)as src;pose proof(m _ old)as bank;pose proof(m _ dest)as out;rewrite model_rename in src,bank,out.
 pose proof(m _ joint)as six0;rewrite TypingViews.model_ren in six0.
 pose proof(m _ full)as cut;pose proof(m _ arg)as A;pose proof(m _ body)as B;pose proof(m _ result)as Y;
 pose proof(m _ candidate)as sel;rewrite fact_rename in cut,A,B,Y,sel.
 pose(copy:=fun op xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ op xs bank raw'(m _ wr)six0 six'(m _ vr)).
 exact(Agreement.agrees J(rn f z)Q(rn f z)K(rn f U)(rn f P)(rn f n)(rn f u)(rn f b)(rn f y)
  (rn f w)(rn f a)(rn f r)(rn f l)raw' six' out
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ fo)src raw' cut)
  (copy _ _ A)(copy _ _ B)(copy _ _ Y)sel).
Qed.
Theorem erased G F O W R V H X K U P n u b y w a r
 (observer:derives G(raw F O))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (scopes:derives G(raw X K))(dest:derives G(raw U P))
 (room:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target X)U))
 (full:derives G(row F O Substitute[Zero;u;b;y]))
 (arg:derives G(row V H Code[n;u;w]))(body:derives G(row V H Code[Succ n;b;a]))
 (result:derives G(row V H Code[n;y;r]))(ws:derives G(row X K Scope[n;w]))(bs:derives G(row X K Scope[Succ n;a])):
 derives G(row U P Substitute[Zero;w;a;r]).
Proof.
 pose(total:=ArithmeticExistingRawSubstitution.construct G X K U P n Zero w a scopes dest room ws bs(zero _ _)).
 eapply ex_elim;[exact total|].
 match goal with |-derives (?M::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G M);pose(cand:=and_right _ _ _(here J M))end.
 pose proof(m _ observer)as og;pose proof(m _ old)as src;pose proof(m _ dest)as dst;rewrite model_rename in og,src,dst.
 pose proof(m _ joint)as six0;rewrite TypingViews.model_ren in six0.
 pose proof(m _ full)as cut;pose proof(m _ arg)as A;pose proof(m _ body)as B;pose proof(m _ result)as Y;
 rewrite fact_rename in cut,A,B,Y.
 pose(eq:=agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ og src six0 dst cut A B Y cand).
 unfold shift_formula;rewrite fact_rename. eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact cand].
Qed.
Print Assumptions erased.
