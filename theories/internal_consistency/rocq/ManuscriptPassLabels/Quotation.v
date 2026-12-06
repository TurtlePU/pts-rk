(** Quote the labels of every native six-rule derivation in the finite
    certificate-label relation. Funding sums the actual requests and local
    register values of this derivation. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticClauseInvariant ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From ManuscriptArithmeticTyping Require SixCode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation quoted:=SixCode.certificate.
Definition labelled {n G s T g}(J:@judgment n G s T g):=literal(encode_term(PassMachine.labels(ActiveLabels.select J))).
Definition rule {n G s T g}(J:@judgment n G s T g):=match J with
 |ax_sort _ _=>SubjectTags.sort_case |ax_var _ _=>SubjectTags.variable_case
 |ax_product _ _ _ _ _=>SubjectTags.product_case |intro_abs _ _ _ _ _ _ _=>SubjectTags.lambda_case
 |elim_app _ _ _ _ _ _ _ _ _=>SubjectTags.application_case |convert _ _=>SubjectTags.conversion_case end.
Definition values {n G s T g}(J:@judgment n G s T g):=match J with
 |ax_sort _ i=>[nc i] |ax_var _ i=>[nc(fin_number i)]
 |ax_product _ a b A B=>[nc a;nc b;SixCode.wire A;SixCode.wire B]
 |intro_abs _ a b A s B P=>[nc a;nc b;SixCode.wire A;SixCode.wire s;SixCode.wire B;quoted P;labelled P]
 |elim_app _ a b A B f u P Q=>[nc a;nc b;SixCode.wire A;SixCode.wire B;SixCode.wire f;SixCode.wire u;quoted P;quoted Q;labelled P;labelled Q]
 |@convert _ _ _ A B _ P e=>[SixCode.wire A;SixCode.wire B;quoted P;literal(encode_equality(proj1_sig e));labelled P] end.
Definition registers {n G s T g}(J:@judgment n G s T g)i:=nth i(values J) Zero.
Lemma code_agrees n G s T g (J:@judgment n G s T g):CertificateLabels.certificate(rule J)(registers J)=quoted J.
Proof. destruct J;reflexivity. Qed.
Lemma labels_agree n G s T g (J:@judgment n G s T g):CertificateLabels.marks(rule J)(registers J)=labelled J.
Proof. destruct J;reflexivity. Qed.
Fixpoint sum xs:=match xs with []=>Zero|x::xs=>Add x(sum xs)end.
Lemma inside G xs i:derives G(Le(nth i xs Zero)(sum xs)).
Proof. revert i;induction xs as [|x xs ih];intros [|i];cbn [nth sum];try apply zero.
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[apply ih|apply ArithmeticDigitBounds.extend_left].
Qed.
Definition fee {n G s T g}(J:@judgment n G s T g):=Add(invoke Tree [quoted J;labelled J])(sum(values J)).
Fixpoint cost {n G s T g}(J:@judgment n G s T g):term:=Add(fee J)(match J with
 |intro_abs _ _ _ _ _ _ P=>cost P |elim_app _ _ _ _ _ _ _ P Q=>Add(cost P)(cost Q)
 |convert P _=>cost P|_=>Zero end).
Lemma node G V H n D s T g (J:@judgment n D s T g)(M:derives G(CertificateLabels.model V H))
 (F:derives G(Le(fee J)V))(P:derives G(CertificateLabels.premises V H(rule J)(registers J))):
 derives G(CertificateLabels.row V H(quoted J)(labelled J)).
Proof.
 rewrite <-code_agrees,<-labels_agree;eapply CertificateLabels.install;[exact M| |exact P|].
 - intros i _;eapply transitive;[apply inside|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact F]].
 - rewrite code_agrees,labels_agree;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact F].
Qed.
Theorem realize G V H n D s T g (J:@judgment n D s T g)(M:derives G(CertificateLabels.model V H)):
 derives G(Le(cost J)V)->derives G(CertificateLabels.row V H(quoted J)(labelled J)).
Proof.
 induction J;intro F;apply node;try exact M.
 all:try solve[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact F]].
 all:try solve[apply eq_reflexivity].
 - apply and_intro;[apply IHJ|apply eq_reflexivity];eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact F].
 - apply and_intro;[apply IHJ1|apply and_intro;[apply IHJ2|apply eq_reflexivity]].
   + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact F]].
   + eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact F]].
 - apply and_intro;[apply IHJ|apply eq_reflexivity];eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact F].
Qed.
Print Assumptions realize.
