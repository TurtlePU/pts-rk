(** Fund the actual contractum's certificate in the already prescribed
    typing and label receivers. The new proof may use a lifted operand
    at any number of leaves and may transform its signed witnesses. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticQuantifierBlocks ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptArithmeticTyping Require TypingRows TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Import Physical Rewrite Growth Pricing Writes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation node:=TypingProgram.node.
Definition whole a g A T f u p q:=node CApplication[a;g;A;T;f;u;p;q].
Lemma swap G B x y:derives G(Eq(Add(Add B x)y)(Add(Add B y)x)).
Proof. eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition_right,ArithmeticAdditionOrder.commutative|apply symmetry,ArithmeticAdditionAssociativity.associative]. Qed.
Theorem charge G X K B z a g A T f u p q body w (M:derives G(Rewrite.table X K))
 (operand:derives G(Storage.paid(Add B q)z))(within_operator:derives G(Le body p))
 (trace:derives G(Rewrite.row X K B z body w)):
 derives G(Storage.paid(Add B(whole a g A T f u p q))w).
Proof.
 pose(sub:=Growth.accepted G X K B z body w(Add B q) M trace(ArithmeticAdditionCancellation.extend_right G B q)operand).
 apply Physical.hit with(body:=body);[exact within_operator|].
 eapply Storage.grow;[exact(Growth.equal_le G _ _ (swap G B q body))|exact sub].
Qed.
Definition paired TV TH LV LH k a h l:=
 let args:=snd(TypingProgram.head_row(Pricing.rule k)a) in
 CertificateLabels.paired LV LH TV TH(a 0)(a 1)(a 2)(written k a)(nth 4 args Zero)
 (CertificateLabels.marks k(label_regs k a h l))(nth 5 args Zero)(nth 6 args Zero).
Lemma written_paired G TV TH LV LH k a h l (H:derives G(written_pair TV TH LV LH k a h l)):derives G(paired TV TH LV LH k a h l).
Proof. destruct k;exact H. Qed.
Theorem at_receivers G W R TV TH LV LH X K k a h l B z i j A T f u p q body
 (M:derives G(Rewrite.table X K))(operand:derives G(Storage.paid(Add B q)z))(site:derives G(Le body p))
 (trace:derives G(Rewrite.row X K B z body(written k a)))
 (payload_width:derives G(Le B W))(old_width:derives G(Le(whole i j A T f u p q)W))
 (six:derives G(TypingProgram.model TV R(Succ W)TH))(labels:derives G(CertificateLabels.model LV LH))
 (six_space:derives G(Le(it 256 W)TV))(label_space:derives G(Le(it 256 W)LV))
 (data:raw_room G W k a)(mark_left:derives G(Le h W))(mark_right:derives G(Le l W))
 (children:derives G(EquationRows.rows TH(Succ TV)(TypingProgram.recursive_rows(Pricing.rule k)a)))
 (original:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(Pricing.rule k)a)))
 (marked:derives G(CertificateLabels.premises LV LH k(label_regs k a h l))):
 derives G(And(Storage.paid(Add B(whole i j A T f u p q))(written k a))(paired TV TH LV LH k a h l)).
Proof.
 pose(paid:=charge G X K B z i j A T f u p q body (written k a)M operand site trace).
 apply and_intro;[exact paid|]. apply written_paired.
 exact(Writes.install G W R TV TH LV LH k a h l B _ six labels six_space label_space data mark_left mark_right
   (Pricing.bill _ _ _ _ payload_width old_width)paid children original marked).
Qed.
Definition sentence:=let v:=Var in ArithmeticQuantifierBlocks.alls 7
 (Imp(Rewrite.table(v 6)(v 5))(Imp(Rewrite.row(v 6)(v 5)(v 4)(v 3)(v 2)(v 1))
 (Imp(Le(v 4)(v 0))(Imp(Storage.paid(v 0)(v 3))(Storage.paid(Add(v 0)(v 2))(v 1)))))).
Theorem universal:derives [] sentence.
Proof. do 7 apply all_intro;do 4 apply imp_intro;eapply Growth.accepted;
 [do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions charge.
Print Assumptions at_receivers.
Print Assumptions universal.
