(** Install an actual six-rule typing head and a label head using only the
    physical sizes of their fields in the common receiver. *)
From Stdlib Require Import List Lia Arith.Compare_dec.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition fit G b (xs:list term):=forall t,In t xs->derives G(Le t b).
Lemma at_field G b xs (F:fit G b xs): Workspace.small G (fun i=>nth i xs Zero)b.
Proof. intro i;destruct(lt_dec i(length xs));[apply F,nth_In;lia|rewrite nth_overflow by lia;apply zero]. Qed.
Lemma typing_address G b n D E c s T g (F:fit G b[n;D;E;c;s;T;g]):
 derives G(Le(invoke ArithmeticCheckerProgram.Rule[n;D;E;c;s;T;g])(Workspace.price b)).
Proof. pose proof(Workspace.pay G(invoke ArithmeticCheckerProgram.Rule[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6])_ _ ltac:(vm_compute;lia)(at_field _ _ _ F))as a;
 rewrite ArithmeticCallSyntax.invoke_subst in a;exact a. Qed.
Lemma label_address G b c h (F:fit G b[c;h]):derives G(Le(invoke Tree[c;h])(Workspace.price b)).
Proof. pose proof(Workspace.pay G(invoke Tree[Var 0;Var 1])_ _ ltac:(vm_compute;lia)(at_field _ _ _ F))as a;rewrite ArithmeticCallSyntax.invoke_subst in a;exact a. Qed.
Lemma typing G V R m H b k a (M:derives G(TypingProgram.model V R m H))(room:derives G(Le(Workspace.price b)V))
 (reg:Workspace.small G a b)(hd:fit G b(snd(head_row k a)))(kind:In k types)
 (inner:derives G(EquationRows.rows H(Succ V)(recursive_rows k a)))(ext:derives G(EquationRows.rows R m(original k a))):
 derives G(fact H(Succ V)(fst(head_row k a))(snd(head_row k a))).
Proof.
 eapply TypingRows.install;[exact M| |exact inner|exact ext| |].
 - intros i _;eapply transitive;[apply reg|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]].
 - destruct k;cbn in kind;try solve[exfalso;intuition discriminate];apply eq_reflexivity.
 - eapply transitive;[|exact room];destruct k;cbn in kind;try solve[exfalso;intuition discriminate];apply typing_address,hd.
Qed.
Lemma label G V H b k a (M:derives G(CertificateLabels.model V H))(room:derives G(Le(Workspace.price b)V))
 (reg:Workspace.small G a b)(head:fit G b[CertificateLabels.certificate k a;CertificateLabels.marks k a])
 (inner:derives G(CertificateLabels.premises V H k a)):
 derives G(CertificateLabels.row V H(CertificateLabels.certificate k a)(CertificateLabels.marks k a)).
Proof.
 apply CertificateLabels.install;[exact M| |exact inner|eapply transitive;[apply label_address,head|exact room]].
 intros i _;eapply transitive;[apply reg|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]].
Qed.
