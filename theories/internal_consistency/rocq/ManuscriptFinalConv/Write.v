(** Install the signed conversion in the two prescribed tables. Pricing the
    written head only needs its physical fields; the two Church erasures may
    occupy the entire receiving six table. *)
From Stdlib Require Import List Lia Compare_dec.
From ManuscriptWholePair Require Request.
From ManuscriptArithmeticElaboration Require ConversionInput NumericFormation.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Writes Pricing.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rr v op xs:=(fact(v 18)(Succ(v 17))op xs).
Definition fields (v:env) A p ep:= [v 6;v 7;v 8;A;v 9;p;ep;v 4;v 10;v 5].
Definition fee G v A p ep z:=forall i,le G(nth i(fields v A p ep)Zero)z.
Theorem rows G (v:env) A p ep x y z
 (banks:derives G(Request.banks v))(fits:fee G v A p ep z)
 (price:le G(it 256 z)(v 22))(six:le G(v 22)(v 17))(labels:le G(v 22)(v 19))
 (child:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(v 6)(v 7)(v 8)p(v 4)(v 5)A(v 10)))
 (left:derives G(rr v Code[v 6;A;x]))(right:derives G(rr v Code[v 6;v 9;y]))
 (edge:derives G(rr v Tree[v 6;ep;x;y])):
 derives G(And(Le(ConversionInput.code A(v 9)p ep)(v 22))(Request.pair v(ConversionInput.code A(v 9)p ep))).
Proof.
 pose(a:=NumericFormation.registers(fields v A p ep)).
 assert(paid:forall i,le G(a i)z).
 { exact fits. }
 pose(head:=Writes.six_addr k a).
 assert(cost:le G head(it 256 z)).
 { unfold head;rewrite <-Writes.six_sub. apply Writes.fits;[apply Writes.six_height|].
   intros i _;eapply transitive;[apply paid|apply ArithmeticTermTowerBounds.increasing]. }
 pose(addr:=transitive _ _ _ _ cost price).
 apply and_intro.
 - exact(transitive _ _ _ _ (ArithmeticCallBounds.call_field G Rule
    (ConversionInput.parent_fields(v 6)(v 7)(v 8)p(v 4)A(v 9)(v 10)ep)3)addr).
 - apply and_intro.
   + eapply ConversionInput.from_entries;[exact(and_left _ _ _(and_right _ _ _ banks))| |exact(transitive _ _ _ _ addr six)].
     exact(and_intro _ _ _ (and_left _ _ _ child)(and_intro _ _ _ left(and_intro _ _ _ right edge))).
   + pose(b:=Pricing.label_regs k a(v 5)Zero).
     assert(bill:forall i,i<CertificateLabels.arity k->le G(b i)(it 32 z)).
     { apply Writes.label_fields;[intros i _;eapply transitive;[apply paid|apply ArithmeticTermTowerBounds.increasing]|
        exact(paid 9)|apply zero]. }
     apply(CertificateLabels.install G(v 19)(v 20)k b(and_right _ _ _(and_right _ _ _ banks))).
     * intros i hi;eapply transitive;[apply bill,hi|]. eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 32 256);lia|].
       exact(transitive _ _ _ _ price labels).
     * exact(and_intro _ _ _ (and_right _ _ _ child)(eq_reflexivity _ _)).
     * change(le G(Writes.label_addr k b)(v 19));rewrite <-Writes.label_sub.
       eapply transitive;[apply Writes.fits;[apply Writes.label_height|exact bill]|exact(transitive _ _ _ _ price labels)].
Qed.
Theorem result G v A p ep x y z
 (banks:derives G(Request.banks v))(fits:fee G v A p ep z)
 (price:le G(it 256 z)(v 22))(six:le G(v 22)(v 17))(labels:le G(v 22)(v 19))
 (child:derives G(CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)(v 6)(v 7)(v 8)p(v 4)(v 5)A(v 10)))
 (left:derives G(rr v Code[v 6;A;x]))(right:derives G(rr v Code[v 6;v 9;y]))
 (edge:derives G(rr v Tree[v 6;ep;x;y])):derives G(Request.result v).
Proof. pose(post:=rows _ _ _ _ _ _ _ _ banks fits price six labels child left right edge).
 exact(Request.put _ _ _ (and_left _ _ _ post)(and_right _ _ _ post)). Qed.
Print Assumptions result.
