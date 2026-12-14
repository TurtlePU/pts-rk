(** Pay for both physical writes at one receiver. Raw payload registers
    have their own bound. The operator, operand, body, conversion child
    and written equality witnesses are charged to the certificate. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticAdditionCancellation ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows GradeInduction.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Physical.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation term_height:=ArithmeticTermTowerBounds.height.
Local Abbreviation kind:=SubjectTags.source_rule.
Import SubjectTags(source_rule,sort_case,variable_case,product_case,lambda_case,application_case,conversion_case).
Definition rule k:=match k with sort_case=>ax_sort|variable_case=>ax_var|product_case=>ax_pi|
 lambda_case=>intro_lam|application_case=>elim_app|conversion_case=>TypingProgram.conversion end.
Definition tag k:=match k with sort_case=>CSort|variable_case=>CVar|product_case=>CProduct|
 lambda_case=>CAbstraction|application_case=>CApplication|conversion_case=>CConversion end.
Definition slots k:=match k with sort_case|variable_case=>[3]|product_case=>[3;4;5;6]|
 lambda_case=>[3;4;5;6;7;8]|application_case=>[3;4;5;6;7;8;9;10]|conversion_case=>[3;4;5;6] end.
Definition written k (a:nat->term):=node(tag k)(map a(slots k)).
Definition proof_slots k:=match k with lambda_case=>[8]|application_case=>[9;10]|conversion_case=>[5;6]|_=>[]end.
Definition label_regs k (a:nat->term) h l i:=nth i(map a(slots k)++[h;l])Zero.
Lemma cert_same k a h l:CertificateLabels.certificate k(label_regs k a h l)=written k a.
Proof. destruct k;reflexivity. Qed.
Definition raw_room G W k (a:nat->term):=forall i,i<TypingRows.arity(rule k)->~In i(proof_slots k)->derives G(Le(a i)W).
Definition code_limit b q:=Exp(Storage.exponent(Add b q)).
Lemma code_bound G b old c(p:derives G(Storage.paid(Add b old)c)):derives G(Le c(code_limit b old)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact p]. Qed.
Lemma bill G b old W (B:derives G(Le b W))(O:derives G(Le old W)):derives G(Le(code_limit b old)(it 32 W)).
Proof. pose(a:=fun i=>nth i[b;old]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(code_limit(Var 0)(Var 1))G a W
  ltac:(intros [|[|j]];[exact B|exact O|destruct j;apply zero]))as h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma by_slot G k a i j (member:nth_error(slots k)j=Some i):derives G(Le(a i)(written k a)).
Proof.
 eapply transitive;[apply(Physical.field_le G (map a(slots k)) j (a i));rewrite nth_error_map,member;reflexivity|].
 eapply transitive;[apply Physical.mass_le|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma joint_bill G B operand old W (h:derives G(Le B W))(o:derives G(Le operand W))(O:derives G(Le old W)):
 derives G(Le(code_limit(Add B operand)old)(it 32 W)).
Proof. pose(a:=fun i=>nth i[B;operand;old]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(code_limit(Add(Var 0)(Var 1))(Var 2))G a W
 ltac:(intros [|[|[|j]]];[exact h|exact o|exact O|destruct j;apply zero]))as H.
 eapply transitive;[exact H|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Lemma numbered_regs G k a W (raw:raw_room G W k a)(amount:derives G(Le(written k a)(it 32 W))):forall i,i<TypingRows.arity(rule k)->derives G(Le(a i)(it 32 W)).
Proof.
 intros i lim;destruct(in_dec Nat.eq_dec i(proof_slots k))as [proof|data].
 2:exact(transitive _ _ _ _ (raw i lim data)(ArithmeticTermTowerBounds.increasing 32 G W)).
 eapply transitive;[|exact amount].
 apply(by_slot _ k a i (i-3)). destruct k;cbn [proof_slots In]in proof;intuition(subst;reflexivity).
Qed.
Lemma registers G k a W b old (raw:raw_room G W k a)(space:derives G(Le(code_limit b old)(it 32 W)))
 (p:derives G(Storage.paid(Add b old)(written k a))):forall i,i<TypingRows.arity(rule k)->derives G(Le(a i)(it 32 W)).
Proof. exact(numbered_regs _ _ _ _ raw(transitive _ _ _ _(code_bound _ _ _ _ p)space)). Qed.
