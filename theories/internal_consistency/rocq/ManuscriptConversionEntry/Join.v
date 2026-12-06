(** Write the literal converted parent using the selected typed and signed keys. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite Pricing Nested Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
From ManuscriptDeletionConversion Require Case Assemble.
From ManuscriptSignedSubstitution Require Frame Operand.
From ManuscriptRetainedChain Require Reached.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptConversionEntry Require View Rows Facts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cv:=SubjectTags.conversion_case.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Definition key C F q r:=node CConversion[C;F;q;r].
Definition child(p a w:env) C q:=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)
 (w 1)(w 3)(w 4)q(w 11)(w 12)C(a 8).
Definition result(p a w:env) C q r:=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)
 (w 1)(w 3)(w 4)(key C(w 13)q r)(w 11)(w 12)(w 13)(a 8).
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Theorem write G p a w C z x y q r (site:Reached.site G p(View.head a)w)
 (data:derives G(Rows.data p a w C z x y))(typed:derives G(child p a w C q))
 (eqn:derives G(fact(p 15)(Succ(p 14))Tree[w 1;r;x;y]))(out:derives G(Le(key C(w 13)q r)(p 22))):
 derives G(result p a w C q r).
Proof.
 pose(d:=Assemble.dst a w C q r x y).
 pose(fixed0:=Reached.fixed site). pose(bounds:=Reached.fits site).
 pose(sz:=and_left _ _ _(and_left _ _ _(and_left _ _ _(Reached.service site)))).
 pose(rows:=Facts.read data). pose(left:=Facts.new_left rows). pose(right:=Facts.new_right rows).
 pose(raw:=ManuscriptSignedSubstitution.Frame.get _ _ ManuscriptSignedSubstitution.Frame.cuts_raw (Facts.setup rows)).
 pose(limit:=receiver _ p 7 _ eq_refl fixed0).
 pose(ex:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3(Facts.cut_left rows))(transitive _ _ _ _ raw limit)).
 pose(ey:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3(Facts.cut_right rows))(transitive _ _ _ _ raw limit)).
 pose(qfit:=transitive _ _ _ _(Pricing.by_slot G cv d 5 2 eq_refl)out).
 pose(rfit:=transitive _ _ _ _(Pricing.by_slot G cv d 6 3 eq_refl)out).
 pose(fit:=fun i(hi:i<16)=>transitive _ _ _ _(bounds i hi)(receiver _ p 9 _ eq_refl fixed0)).
 pose(cf:=transitive _ _ _ _(Pricing.by_slot G cv d 3 0 eq_refl)out).
 pose(grade:=and_left _ _ _ sz).

 apply and_intro.
 - apply(Install.typing _ _ _ _ _(p 22)conversion d(receiver _ p 0 _ eq_refl fixed0)(receiver _ p 4 _ eq_refl fixed0)).
   + apply Install.at_field;collect;first[exact ex|exact ey|exact qfit|exact rfit|exact cf|exact grade|apply fit;lia].
   + change(Install.fit G(p 22)[w 1;w 3;w 4;Pricing.written cv d;w 11;w 13;a 8]);collect;
       first[exact out|exact grade|apply fit;lia].
   + cbn;auto 8.
   + exact(and_intro _ _ _ (and_left _ _ _ typed)(and_intro _ _ _ left(and_intro _ _ _ right(and_intro _ _ _ eqn(eq_reflexivity _ _))))).
   + apply eq_reflexivity.
 - apply(Install.label _ _ _(p 22)cv(fun i=>nth i[C;w 13;q;r;w 12]Zero)
        (receiver _ p 1 _ eq_refl fixed0)(receiver _ p 5 _ eq_refl fixed0)).
   + apply Install.at_field;collect;first[exact cf|exact qfit|exact rfit|apply fit;lia].
   + change(Install.fit G(p 22)[Pricing.written cv d;w 12]);collect;first[exact out|apply fit;lia].
   + exact(and_intro _ _ _(and_right _ _ _ typed)(eq_reflexivity _ _)).
Qed.
Print Assumptions write.
