(** Install the sort and product heads from the actual typing and erasure
    rows. A product carries two erased children at different depths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticTreeDeductions ArithmeticCallArguments ArithmeticPairSquaring.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptErasureShift Require Induction.
From ManuscriptSignedShift Require Gather Tickets RawBuild.
From ManuscriptOperandWeakening Require Install Conversion CertificatePrice Result.
From ManuscriptOperandWalk Require Import WalkCalls Parts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation zsort:=SubjectTags.zero_sort.
Definition certificate (pi:bool)(a:env):=if pi then TypingProgram.node CProduct[a 3;a 4;a 5;a 6] else TypingProgram.node CSort[a 3].
Lemma inert G pi V H a h (m:derives G(CertificateLabels.model V H))(row:derives G(CertificateLabels.row V H(certificate pi a)h)):
 derives G(Eq h zsort).
Proof. eapply(LabelViews.inspect _ _ _ _ _ _ m row);intros k J f v mv C H0 kids;destruct pi,k;unfold certificate in C;rewrite LabelViews.code_ren in C;
 first[exact(symmetry _ _ _ H0)|apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
Qed.
Lemma zero_mark G p op a w(t:task G p op a w)(pi:bool)(head:coordinates op a 0=certificate pi a):derives G(Eq(w 6)zsort).
Proof. pose proof(marks t)as label;rewrite head in label.
 pose(h:=inert G pi _ _ a _ (donor_labels(services(origin t)))label).
 apply(ArithmeticOperationLeaves.shift_sort_value G(p 6)(p 7)(Succ(p 6))(w 1)(nc 0)_ (shift_raw _ _(base _ _(funds(services(origin t)))))).
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact h|apply eq_reflexivity|exact(labels t)]. Qed.
Theorem sort_case:branch ax_sort.
Proof.
 intros G p a w src req;pose(t:={|origin:=src;request:=req|});pose(S:=services src);pose(F:=funds S);pose(M:=base _ _ F);pose(sm:=shift_raw _ _ M).
 pose(es:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ sm(subject t)).
 pose(et:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ sm(classifier t)).
 pose(eh:=zero_mark _ _ _ _ _ t false eq_refl).
 eapply(Parts.retarget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ es)(symmetry _ _ _ eh)(symmetry _ _ _ et)).
 pose(c:=TypingProgram.node CSort[a 3]);pose(v:=fun i=>nth i[Succ(a 0);w 2;w 3;a 3;a 4]Zero).
 pose(fit:=fits t);pose(wf:=context t).
 pose(c0:=physical _ _ S _ (Workspace.field _ _ _ _ _ 3(source_row src))).
 pose(s0:=physical _ _ S _ (Workspace.field _ _ _ _ _ 4(source_row src))).
 pose(t0:=physical _ _ S _ (Workspace.field _ _ _ _ _ 5(source_row src))).
 pose(n0:=physical _ _ S _ (locals src 3 ltac:(cbn;lia)));pose(i0:=physical _ _ S _ (locals src 4 ltac:(cbn;lia))).
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ c(ArithmeticPairSquaring.lower _ _));apply and_intro.
 - apply(Install.typing _ _ _ _ _ (p 6) ax_sort v(target_six _ _ M)(six_room _ _ M)).
   + apply Install.at_field;collect;first[assumption|apply fit;cbn[In];tauto].
   + change(Install.fit G(p 6)[Succ(a 0);w 2;w 3;c;sort(a 3);zsort;Zero]);collect;
     first[exact c0|exact s0|exact t0|apply zero|apply fit;cbn[In];tauto].
   + cbn;auto.
   + apply and_intro;[part wf|apply eq_reflexivity].
   + apply and_intro;[exact(old_end _ (bank p) _ _ F(original_rows src 0 _ _ eq_refl))|apply eq_reflexivity].
 - apply(Install.label _ _ _ (p 6) SubjectTags.sort_case (fun i=>nth i[a 3]Zero)(receiver_labels S)(label_room S)).
   + apply Install.at_field;collect;exact n0.
   + change(Install.fit G(p 6)[c;zsort]);collect;first[exact c0|exact t0].
   + apply eq_reflexivity.
Qed.
