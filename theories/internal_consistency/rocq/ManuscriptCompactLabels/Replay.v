(** Install the same six label clauses. The physical certificate bounds its
    stored locals. Every additional local is a child's reconstructed label. *)
From Stdlib Require Import List Lia Arith.Compare_dec Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticClauseInvariant ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticFormulaActions.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptCompactLabels Require Price.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row := CertificateLabels.row.
Definition result X Y c h:=And(Storage.paid c h)(Imp(Le(Price.width c)X)(row X Y c h)).
Lemma result_sub X Y c h s:subst_formula s(result X Y c h)=
 result(subst_term s X)(subst_term s Y)(subst_term s c)(subst_term s h).
Proof. unfold result,CertificateLabels.row;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma result_ren X Y c h f:rename_formula f(result X Y c h)=
 result(rename_term f X)(rename_term f Y)(rename_term f c)(rename_term f h).
Proof. unfold result,CertificateLabels.row;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma transport G X Y c c' h h' (C:derives G(Eq c c'))(H:derives G(Eq h h'))
 (r:derives G(result X Y c h)):derives G(result X Y c' h').
Proof.
 pose proof(eq_subst G c c'(result(shift_term X)(shift_term Y)(Var 0)(shift_term h)))as A.
 pose proof(eq_subst G h h'(result(shift_term X)(shift_term Y)(shift_term c')(Var 0)))as B.
 unfold inst in A,B;rewrite !result_sub in A,B;cbn[subst_term replace_zero] in A,B;
 rewrite !ArithmeticEquality.instantiate_shift_term in A,B;exact(B H(A C r)).
Qed.
Lemma locals G X Y k a (small:derives G(Le(CertificateLabels.certificate k a)X))
 (rows:LabelViews.inputs G X Y k a):forall i,i<CertificateLabels.arity k->derives G(Le(a i)X).
Proof.
 intros i l;destruct (lt_dec i (Price.count k)) as [phys|tail].
 - eapply transitive;[exact(Price.physical _ _ _ _ phys)|].
   eapply transitive;[apply(Price.extra 0);lia|exact small].
 - destruct k;cbn [Price.count CertificateLabels.arity] in *;try lia.
   + replace i with 6 by lia;exact(Workspace.field _ _ _ _ _ 1(rows 0 _ _ eq_refl)).
   + destruct (Nat.eq_dec i 8)as [->|ne];[exact(Workspace.field _ _ _ _ _ 1(rows 0 _ _ eq_refl))|].
     replace i with 9 by lia;exact(Workspace.field _ _ _ _ _ 1(rows 1 _ _ eq_refl)).
   + replace i with 4 by lia;exact(Workspace.field _ _ _ _ _ 1(rows 0 _ _ eq_refl)).
Qed.
Lemma premises G X Y k a (rows:LabelViews.inputs G X Y k a):derives G(CertificateLabels.premises X Y k a).
Proof. destruct k;try apply eq_reflexivity.
 - apply and_intro;[exact(rows 0 _ _ eq_refl)|apply eq_reflexivity].
 - apply and_intro;[exact(rows 0 _ _ eq_refl)|apply and_intro;[exact(rows 1 _ _ eq_refl)|apply eq_reflexivity]].
 - apply and_intro;[exact(rows 0 _ _ eq_refl)|apply eq_reflexivity].
Qed.
Theorem node G X Y k a (M:derives G(CertificateLabels.model X Y))
 (IH:forall i p h,nth_error(CertificateLabels.children k a)i=Some[p;h]->derives G(result X Y p h)):
 derives G(result X Y(CertificateLabels.certificate k a)(CertificateLabels.marks k a)).
Proof.
 pose(c:=CertificateLabels.certificate k a);pose(h:=CertificateLabels.marks k a).
 pose(bill:=Price.node G k a(fun i p h edge=>and_left _ _ _(IH i p h edge))).
 apply and_intro;[exact bill|apply imp_intro].
 pose(ctx:=Le(Price.width c)X::G).
 pose(fee:=here G(Le(Price.width c)X)).
 pose(head:=transitive _ _ _ _ (under _ _ _ (Price.head G c h bill))fee).
 assert(rows:LabelViews.inputs ctx X Y k a).
 { intros i p u edge;eapply imp_elim;[exact(under _ _ _(and_right _ _ _(IH _ _ _ edge)))|].
   eapply transitive;[|exact fee]. apply Price.mono,ArithmeticCallBounds.forget_successor.
   exact(Price.strict _ _ _ _ _ _ edge). }
 eapply CertificateLabels.install;[apply under;exact M| |exact(premises _ _ _ _ _ rows)|exact head].
 eapply locals;[|exact rows]. eapply transitive;[exact(ArithmeticCallBounds.call_field ctx Tree[c;h]0)|exact head].
Qed.
Print Assumptions node.
