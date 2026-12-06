(** Install the Rule and Tree rows on the same new proof number. The new
    equation in conversion is charged as a proof slot, just like the child. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Import Pricing.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation height:=ArithmeticTermTowerBounds.height.
Definition six_addr k a:=EquationProgram.request(head_row(Pricing.rule k)a).
Definition label_addr k a:=invoke Tree[CertificateLabels.certificate k a;CertificateLabels.marks k a].
Definition trim n (a:nat->term)i:=if i <? n then a i else Zero.
Lemma six_height k:height(six_addr k Var)<=224.
Proof. destruct k;vm_compute;lia. Qed.
Lemma label_height k:height(label_addr k Var)<=224.
Proof. destruct k;vm_compute;lia. Qed.
Ltac commute:=repeat first[rewrite ArithmeticCallSyntax.invoke_subst|rewrite ArithmeticContextInsertionSyntax.binary_subst|
 rewrite ArithmeticTypedVariable.unary_subst|rewrite TypingRows.codes_sub|rewrite TypingRows.nat_sub|
 progress cbn [map subst_term]].
Lemma six_sub k a:subst_term(trim(TypingRows.arity(Pricing.rule k))a)(six_addr k Var)=six_addr k a.
Proof. destruct k;unfold six_addr,EquationProgram.request;cbn [Pricing.rule head_row typing fst snd];
 unfold node,sort,var,ap,lam,prod;commute;reflexivity. Qed.
Lemma label_sub k a:subst_term(trim(CertificateLabels.arity k)a)(label_addr k Var)=label_addr k a.
Proof. destruct k;unfold label_addr;cbn [CertificateLabels.certificate CertificateLabels.marks];
 unfold node,SubjectTags.grades,SubjectTags.zero_sort,lam,ap,var;commute;reflexivity. Qed.
Lemma fits G W t n a (size:height t<=224)(bound:forall i,i<n->derives G(Le(a i)(it 32 W))):
 derives G(Le(subst_term(trim n a)t)(it 256 W)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound with(B:=it 32 W)|].
 - intro i;unfold trim;destruct(i<?n)eqn:q;[apply bound,Nat.ltb_lt,q|apply zero].
 - change(derives G(Le(it(height t)(it 32 W))(it 224(it 32 W))));apply ArithmeticTermTowerBounds.height_monotone,size. Qed.
Lemma label_fields G W k a h l (r:forall i,i<TypingRows.arity(Pricing.rule k)->derives G(Le(a i)(it 32 W)))
 (h0:derives G(Le h W))(l0:derives G(Le l W)):forall j,j<CertificateLabels.arity k->derives G(Le(label_regs k a h l j)(it 32 W)).
Proof. intros j bound;destruct k;destruct j as [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]];cbn [CertificateLabels.arity]in bound;try lia;
 cbn [label_regs slots map List.app nth];first[apply r;cbn;lia|
 eapply transitive;[exact h0|apply ArithmeticTermTowerBounds.increasing]|
 eapply transitive;[exact l0|apply ArithmeticTermTowerBounds.increasing]]. Qed.
Definition written_pair TV TH LV LH k a h l:=
 let args:=snd(head_row(Pricing.rule k)a)in
 And(fact TH(Succ TV)ArithmeticCheckerProgram.Rule args)
 (CertificateLabels.row LV LH(written k a)(CertificateLabels.marks k(label_regs k a h l))).
Theorem numbered G W R TV TH LV LH k a h l
 (T:derives G(TypingProgram.model TV R(Succ W)TH))(L:derives G(CertificateLabels.model LV LH))
 (six_space:derives G(Le(it 256 W)TV))(label_space:derives G(Le(it 256 W)LV))
 (raw:raw_room G W k a)(mark_left:derives G(Le h W))(mark_right:derives G(Le l W))
 (amount:derives G(Le(written k a)(it 32 W)))
 (children:derives G(EquationRows.rows TH(Succ TV)(recursive_rows(Pricing.rule k)a)))
 (original:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(Pricing.rule k)a)))
 (labels:derives G(CertificateLabels.premises LV LH k(label_regs k a h l))):
 derives G(written_pair TV TH LV LH k a h l).
Proof.
 pose(regs:=numbered_regs G k a W raw amount).
 pose(marks:=label_fields _ _ _ _ _ _ regs mark_left mark_right).
 pose(gap:=ArithmeticTermTowerBounds.height_monotone 32 256 ltac:(lia) G W).
 apply and_intro.
 - assert(addr:derives G(Le(six_addr k a)TV)) by(eapply transitive;[rewrite <-six_sub;apply fits;[apply six_height|exact regs]|exact six_space]).
   pose(row:=TypingRows.install G TV R(Succ W)TH(Pricing.rule k)a T(fun i bound=>transitive _ _ _ _ (regs i bound)(transitive _ _ _ _ gap six_space))
     children original ltac:(destruct k;apply eq_reflexivity)addr);destruct k;exact row.
 - rewrite <-(cert_same k a h l);eapply CertificateLabels.install;[exact L| |exact labels|].
   + intros i range;exact(transitive _ _ _ _ (marks i range)(transitive _ _ _ _ gap label_space)).
   + change(derives G(Le(label_addr k(label_regs k a h l))LV));eapply transitive;[rewrite <-label_sub;apply fits;[apply label_height|exact marks]|exact label_space].
Qed.
Theorem install G W R TV TH LV LH k a h l b old
 (T:derives G(TypingProgram.model TV R(Succ W)TH))(L:derives G(CertificateLabels.model LV LH))
 (six_space:derives G(Le(it 256 W)TV))(label_space:derives G(Le(it 256 W)LV))
 (raw:raw_room G W k a)(mark_left:derives G(Le h W))(mark_right:derives G(Le l W))
 (space:derives G(Le(code_limit b old)(it 32 W)))(cert:derives G(Storage.paid(Add b old)(written k a)))
 (children:derives G(EquationRows.rows TH(Succ TV)(recursive_rows(Pricing.rule k)a)))
 (original:derives G(EquationRows.rows R(Succ W)(TypingProgram.original(Pricing.rule k)a)))
 (labels:derives G(CertificateLabels.premises LV LH k(label_regs k a h l))):
 derives G(written_pair TV TH LV LH k a h l).
Proof. exact(numbered G W R TV TH LV LH k a h l T L six_space label_space raw mark_left mark_right
 (transitive _ _ _ _(code_bound _ _ _ _ cert)space) children original labels). Qed.
Print Assumptions numbered.
Print Assumptions install.
