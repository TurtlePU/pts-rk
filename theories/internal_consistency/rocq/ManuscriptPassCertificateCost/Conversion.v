(** Rebuild an actual six-rule conversion and its label row from its
    rewritten child and its independently rewritten, written equality. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Physical Pricing Writes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cert A B p e:=node CConversion[A;B;p;e].
Definition regs n D E A B p eqp s g u v i:=nth i[n;D;E;A;B;p;eqp;s;g;u;v]Zero.
Lemma price G b A B p eqp A' B' p' eqp' (a:derives G(Le A' b))(c:derives G(Le B' b))
 (child:derives G(Storage.paid(Add b p)p'))(equation:derives G(Storage.paid(Add b eqp)eqp')):
 derives G(Storage.paid(Add b(cert A B p eqp))(cert A' B' p' eqp')).
Proof. eapply Physical.rebuild;[cbn;lia|]. intros [|[|[|[|i]]]] t h;cbn in h;try(destruct i;discriminate);injection h as <-.
 - apply Physical.raw_field,a.
 - apply Physical.raw_field,c.
 - exact(Physical.child_field G b [A;B;p;eqp] 2 _ _ eq_refl child).
 - exact(Physical.child_field G b [A;B;p;eqp] 3 _ _ eq_refl equation). Qed.
Definition data G W (xs:list term):=forall i,derives G(Le(nth i xs Zero)W).
Theorem write G W R TV TH LV LH b n D E A B p e C F q r s h g u v
 (six:derives G(TypingProgram.model TV R(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (space:derives G(Le(it 256 W)TV))(mark_space:derives G(Le(it 256 W)LV))
 (width:derives G(Le b W))(source:derives G(Le(cert A B p e)W))
 (fields:data G b[n;D;E;C;F;s;h;g;u;v])
 (proof_price:derives G(Storage.paid(Add b p)q))(signed_price:derives G(Storage.paid(Add b e)r))
 (child:derives G(CertificateLabels.paired LV LH TV TH n D E q s h C g))
 (left:derives G(fact TH(Succ TV)Code[n;C;u]))(right:derives G(fact TH(Succ TV)Code[n;F;v]))
 (signed:derives G(fact TH(Succ TV)Tree[n;r;u;v])):
 derives G(And(Storage.paid(Add b(cert A B p e))(cert C F q r))
   (CertificateLabels.paired LV LH TV TH n D E(cert C F q r)s h F g)).
Proof.
 pose(a:=regs n D E C F q r s g u v).
 pose(cost:=price G b A B p e C F q r (fields 3)(fields 4)proof_price signed_price).
 apply and_intro;[exact cost|].
 assert(raw:Pricing.raw_room G W SubjectTags.conversion_case a).
 { intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] ar other;cbn [Pricing.rule TypingRows.arity]in ar;try lia;
   try solve[exfalso;apply other;cbn [proof_slots In];intuition].
   all:eapply transitive;[|exact width].
   all:unfold a,regs;cbn [nth];first[exact(fields 0)|exact(fields 1)|exact(fields 2)|exact(fields 3)|
   exact(fields 4)|exact(fields 5)|exact(fields 7)|exact(fields 8)|exact(fields 9)]. }
 pose(H:=Writes.install G W R TV TH LV LH SubjectTags.conversion_case a h Zero b (cert A B p e)six labels space mark_space raw
   (transitive _ _ _ _ (fields 6)width)(zero _ _) (Pricing.bill _ _ _ _ width source)cost).
 apply H.
 - exact(and_intro _ _ _(and_left _ _ _ child)(and_intro _ _ _ left(and_intro _ _ _ right(and_intro _ _ _ signed(eq_reflexivity _ _))))).
 - apply eq_reflexivity.
 - exact(and_intro _ _ _(and_right _ _ _ child)(eq_reflexivity _ _)).
Qed.
Print Assumptions price.
Print Assumptions write.
