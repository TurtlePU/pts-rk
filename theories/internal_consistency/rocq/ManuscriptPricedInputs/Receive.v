(** Combine a projected family and a forward operand edge with the two
    physical classifier cuts. The four source tables may be independent. *)
From ManuscriptPricedInputs Require Align.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptPassCertificateCost Require Physical.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptSourceSix Require Import SignedRows.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Definition cut W R u B T := fact R(Succ W)Substitute[Zero;u;B;T].
Definition seed W V A S F C := Physical.mass [W;V;A;S;F;C].

Record sides G U P X K n u B T w b v D Y o t eb back :=
 { principal : derives G(Cuts.side X K U P n u B T w b);
   caller : derives G(Cuts.side X K U P n v D Y o t);
   family : derives G(Edge.tree X K(Succ n)eb b t);
   operand : derives G(Edge.tree X K n back w o) }.
#[global] Arguments principal {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments caller {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments family {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.
#[global] Arguments operand {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _.

Theorem at_receiver G W R V H A L S M F N C I U P X K n u B T w b v D Y o t eb eu
 (fm:derives G(raw W R))(fs:derives G(six V H W R))
 (am:derives G(raw A L))(asix:derives G(six S M A L))(pm:derives G(raw F N))(cm:derives G(raw C I))
 (dst:derives G(raw U P))(recv:derives G(six X K U P))
 (rw:le G(seed W V A S F C)U)(sw:le G(Workspace.price(seed W V A S F C))X)
 (cb:derives G(erases V H(Succ n)B b))(cd:derives G(erases V H(Succ n)D t))
 (body:derives G(Edge.tree V H(Succ n)eb b t))
 (co:derives G(erases S M n v o))(cu:derives G(erases S M n u w))(arg:derives G(Edge.tree S M n eu o w))
 (pcut:derives G(cut F N u B T))(ccut:derives G(cut C I v D Y)):
 sides G U P X K n u B T w b v D Y o t eb (unary ESym eu).
Proof.
 pose(z:=seed W V A S F C).
 pose(fits:=Physical.field_le G [W;V;A;S;F;C]).
 pose(small:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)sw).
 pose(fcopy:=fun k xs=>AgreementRebase.store G W R V H U P X K k xs fm dst
  (transitive _ _ _ _ (fits 0 W eq_refl)rw)fs recv(transitive _ _ _ _ (fits 1 V eq_refl)small)).
 pose(acopy:=fun k xs=>AgreementRebase.store G A L S M U P X K k xs am dst
  (transitive _ _ _ _ (fits 2 A eq_refl)rw)asix recv(transitive _ _ _ _ (fits 3 S eq_refl)small)).
 pose(l:=ArithmeticModelCarrier.original_fact G F U N P Substitute _ (transitive _ _ _ _ (fits 4 F eq_refl)rw)pm dst pcut).
 pose(r:=ArithmeticModelCarrier.original_fact G C U I P Substitute _ (transitive _ _ _ _ (fits 5 C eq_refl)rw)cm dst ccut).
 constructor.
 - exact(and_intro _ _ _ (acopy _ _ cu)(and_intro _ _ _(fcopy _ _ cb)l)).
 - exact(and_intro _ _ _ (acopy _ _ co)(and_intro _ _ _(fcopy _ _ cd)r)).
 - exact(fcopy _ _ body).
 - exact(Align.reverse G S M X K U P n eu o w z recv sw(fits 3 S eq_refl)arg(acopy _ _ arg)).
Qed.
Print Assumptions at_receiver.
