(** Rebuild the principal abstraction from the recursively substituted body.
    The child is at the actual extended shortened type and grade telescopes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Physical Pricing Writes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cert a b A t B p:=node CAbstraction [a;b;A;t;B;p].
Definition registers n D E a b A t B p i j g z:=nth z [n;D;E;a;b;A;t;B;p;i;j;g] Zero.
Lemma price G credit a b A t B p X u Y q
 (small:forall i,derives G (Le (nth i [a;b;X;u;Y] Zero) credit))
 (child:derives G (Storage.paid (Add credit p) q)):
 derives G (Storage.paid (Add credit (cert a b A t B p)) (cert a b X u Y q)).
Proof.
 apply Physical.rebuild;[cbn;lia|].
 intros [|[|[|[|[|[|i]]]]]] v occ;cbn in occ;try (destruct i;discriminate);injection occ as <-.
 - apply Physical.raw_field;exact (small 0).
 - apply Physical.raw_field;exact (small 1).
 - apply Physical.raw_field;exact (small 2).
 - apply Physical.raw_field;exact (small 3).
 - apply Physical.raw_field;exact (small 4).
 - exact (Physical.child_field G credit [a;b;A;t;B;p] 5 _ _ eq_refl child).
Qed.
Theorem write G W R TV TH LV LH credit n D E a b A t B p X u Y q h i j g
 (six:derives G (TypingProgram.model TV R (Succ W) TH)) (labels:derives G (CertificateLabels.model LV LH))
 (room:derives G (Le (it 256 W) TV)) (mark_room:derives G (Le (it 256 W) LV))
 (width:derives G (Le credit W)) (old:derives G (Le (cert a b A t B p) W))
 (raw:Pricing.raw_room G W SubjectTags.lambda_case (registers n D E a b X u Y q i j g))
 (fields:forall z,derives G (Le (nth z [a;b;X;u;Y] Zero) credit)) (label:derives G (Le h W))
 (cost:derives G (Storage.paid (Add credit p) q))
 (child:derives G (CertificateLabels.paired LV LH TV TH (Succ n) (TypingProgram.extend D X) (TypingProgram.extend E i) q u h Y j))
 (domain:derives G (fact R (Succ W) Natural [a;i])) (codomain:derives G (fact R (Succ W) Natural [b;j]))
 (rank:derives G (fact R (Succ W) Maximum [Succ i;j;g])) :
 derives G (And (Storage.paid (Add credit (cert a b A t B p)) (cert a b X u Y q))
  (CertificateLabels.paired LV LH TV TH n D E (cert a b X u Y q) (lam X u) (lam (SubjectTags.grades a b) h) (prod a b X Y) g)).
Proof.
 pose (bill:=price G credit a b A t B p X u Y q fields cost).
 apply and_intro;[exact bill|].
 apply (Writes.install G W R TV TH LV LH SubjectTags.lambda_case (registers n D E a b X u Y q i j g) h Zero credit
   (cert a b A t B p) six labels room mark_room raw label (zero _ _) (Pricing.bill G credit _ W width old) bill).
 - exact (and_intro _ _ _ (and_left _ _ _ child) (eq_reflexivity _ _)).
 - exact (and_intro _ _ _ domain (and_intro _ _ _ codomain (and_intro _ _ _ rank (eq_reflexivity _ _)))).
 - exact (and_intro _ _ _ (and_right _ _ _ child) (eq_reflexivity _ _)).
Qed.
Print Assumptions write.
