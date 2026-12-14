(** Each certificate constructor pays for its exact label, including three
    nested constructors in a lambda's grade annotation. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticNumericEnvelopes ArithmeticNumericSlack
 ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticOrderDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import SubjectTags (source_rule,sort_case,variable_case,product_case,lambda_case,application_case,conversion_case).
Local Abbreviation env := (nat->term).
Definition count k := match k with sort_case|variable_case=>1|product_case|conversion_case=>4
 |lambda_case=>6|application_case=>8 end.
Definition tag k := match k with sort_case=>CSort|variable_case=>CVar|product_case=>CProduct
 |lambda_case=>CAbstraction|application_case=>CApplication|conversion_case=>CConversion end.
Definition fields k (a:env) := map a (seq 0 (count k)).
Lemma layout k a : CertificateLabels.certificate k a=TypingProgram.node(tag k)(fields k a).
Proof. destruct k;reflexivity. Qed.
Lemma slot G xs i x (occ:nth_error xs i=Some x):derives G(Le x (codes xs)).
Proof. revert i x occ;induction xs as [|u xs ih];intros [|i] x occ;cbn in occ;try discriminate.
 - injection occ as <-;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply transitive;[exact(ih i x occ)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma physical G k a i (idx:i<count k): derives G(Le(a i)(codes(fields k a))).
Proof. apply(slot _ _ i);unfold fields;rewrite nth_error_map;
 rewrite (nth_error_nth' _ 0) by (rewrite length_seq;exact idx).
 rewrite seq_nth by exact idx;reflexivity. Qed.
Lemma extra n G k a (ok:n<=32):derives G(Le(Storage.steps n(codes(fields k a)))(CertificateLabels.certificate k a)).
Proof. rewrite layout;eapply transitive;[|apply Storage.pair_space,ok].
 generalize (codes(fields k a)) as x;intros x;induction n;[apply ArithmeticDigitBounds.extend_left|].
 apply ArithmeticSuccessorDeductions.successor_monotone,IHn;lia. Qed.
Lemma child G k a i p h (occ:nth_error(CertificateLabels.children k a)i=Some[p;h]):
 derives G(Le p(codes(fields k a))).
Proof. destruct k;destruct i as [|[|i]];cbn [CertificateLabels.children nth_error] in occ;
 try discriminate;try (destruct i;discriminate);injection occ as <- <-;
 first [exact(physical G lambda_case a 5 ltac:(cbn;lia))|
 exact(physical G application_case a 6 ltac:(cbn;lia))|
 exact(physical G application_case a 7 ltac:(cbn;lia))|
 exact(physical G conversion_case a 2 ltac:(cbn;lia))]. Qed.
Lemma strict G k a i p h (occ:nth_error(CertificateLabels.children k a)i=Some[p;h]):
 derives G(Le(Succ p)(CertificateLabels.certificate k a)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(child _ _ _ _ _ _ occ)|apply(extra 1);lia]. Qed.

Theorem node G k a
 (IH:forall i p h,nth_error(CertificateLabels.children k a)i=Some[p;h]->derives G(Storage.paid p h)):
 derives G(Storage.paid(CertificateLabels.certificate k a)(CertificateLabels.marks k a)).
Proof.
 set(s:=codes(fields k a)).
 assert(input:forall i,i<count k->derives G(Storage.paid s(a i)))by(intros;apply Storage.raw,physical;assumption).
 assert(sub:forall i p h,nth_error(CertificateLabels.children k a)i=Some[p;h]->derives G(Storage.paid s h)).
 { intros i p h edge;eapply Storage.grow;[exact(child _ _ _ _ _ _ edge)|exact(IH _ _ _ edge)]. }
 destruct k.
 - eapply Storage.grow;[apply(extra 1);lia|apply Storage.unary_cell;[cbn;lia|apply(Storage.leaf _ _ NZero);cbn;lia]].
 - eapply Storage.grow;[apply(extra 1);lia|apply Storage.unary_cell;[cbn;lia|apply input;cbn;lia]].
 - eapply Storage.grow;[apply(extra 1);lia|apply Storage.unary_cell;[cbn;lia|apply(Storage.leaf _ _ NZero);cbn;lia]].
 - eapply Storage.grow;[apply(extra 3);lia|].
   apply Storage.binary_cell;[cbn;lia|apply Storage.binary_cell;[cbn;lia| |]|].
   + apply Storage.unary_cell;[cbn;lia|apply input;cbn;lia].
   + apply Storage.unary_cell;[cbn;lia|apply input;cbn;lia].
   + eapply Storage.grow;[apply successor_right,successor_right,reflexive|exact(sub 0 (a 5)(a 6) eq_refl)].
 - eapply Storage.grow;[apply(extra 1);lia|].
   apply Storage.binary_cell;[cbn;lia|exact(sub 0 (a 6)(a 8) eq_refl)|exact(sub 1 (a 7)(a 9) eq_refl)].
 - eapply Storage.grow;[apply(extra 0);lia|exact(sub 0 (a 2)(a 4) eq_refl)].
Qed.
Definition width z:=Exp(ArithmeticCallEnvelope.level 3(Storage.exponent z)).
Lemma mono G c z (cap:derives G(Le c z)):derives G(Le(width c)(width z)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,
 ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,cap. Qed.
Lemma head G c h (bill:derives G(Storage.paid c h)):derives G(Le(invoke Tree[c;h])(width c)).
Proof. apply ArithmeticCallEnvelope.call_bound;[apply Storage.room|exact(Storage.raw G c c(reflexive _ _),(bill,tt))]. Qed.
Definition stages:=ArithmeticTermTowerBounds.height(width(Var 0)).
Lemma tower G z:derives G(Le(width z)(ArithmeticTermTowerBounds.iterate stages z)).
Proof. exact(ArithmeticTermTowerBounds.expression_bound (width(Var 0)) G (fun _=>z) z(fun _=>reflexive _ _)). Qed.
Eval vm_compute in stages.
Print Assumptions node.
Print Assumptions tower.
