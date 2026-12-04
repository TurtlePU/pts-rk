(** Both cases use the literal incoming certificate. Conversion invokes
    the child hypothesis at the original cutoff and a freshly shifted
    intermediate classifier. The variable calls the shared splice reader. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticIndexBump.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptSignedShift Require ScopedShift.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptOperandWeakening Require VariableMarks VariableNode Result Conversion Install.
From ManuscriptOperandScope Require Telescope.
From ManuscriptOperandInsertion Require Interior.
From ManuscriptOperandWalk Require Import WalkCalls.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation regs:=TypingInduction.regs.
Theorem variable:branch ax_var.
Proof.
 intros G p a w src req;pose(t:={|origin:=src;request:=req|});pose(S:=services src);pose(F:=funds S).
 pose(M:=shift_raw _ _(base _ _ F));pose(ni:=original_rows src 0 _ _ eq_refl);pose(N:=old_shift _ (bank p) _ _ F ni).
 pose(v:=VariableMarks.at_leaf G _ _ (a 3)(w 4)(donor_labels S)(marks t)).
 pose(l:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G(w 1))v(eq_reflexivity G(w 6))(labels t)).
 eapply(VariableNode.inspect G(p 6)(p 7)(w 1)(a 3)(a 4)(w 5)(w 6)_ M N(subject t)l).
 intros J f m d j es eh num bump;rewrite changed_output by (cbn;auto).
 pose(tt:=moved _ _ _ _ _ _ _ m t);pose(ss:=origin tt);pose(A:=services ss);pose(fr:=context tt).
 pose(rc:=original_rows ss);pose(cd:=recursive ss);pose(arg:=mapped(rn f)a);pose(pp:=mapped(rn f)p);pose(ww:=mapped(rn f)w).
 pose(nu:=old_shift _ (bank pp) _ _ (funds A)(rc 0 _ _ eq_refl)).
 eapply(Interior.write J(bank pp)(pp 14)(pp 15)(pp 18)(pp 19)(pp 18)(pp 20)
 (arg 0)(arg 1)(arg 2)(ww 2)(ww 3)(ww 1)(arg 3)(arg 4)d j(ww 5)(ww 6)(arg 5)(ww 7)(arg 6)
 (funds A)(lookup_room A)(receiver_labels A)(label_room A)(insertion_model A)).
 - part fr.
 - exact(Telescope.from_typing _ (bank pp) _ _ _ _ _ _ _ (funds A)(source_row ss)).
 - part fr.
 - part fr.
 - exact(rc 1 _ _ eq_refl).
 - exact(cd 1 _ _ eq_refl).
 - exact(classifier tt).
 - exact bump.
 - exact nu.
 - exact num.
 - exact(Workspace.field _ _ _ _ _ 3(source_row ss)).
 - collect;apply(fits tt);cbn[In coordinates TypingInduction.regs WeakRows.head head_row nth snd TypingProgram.typing];tauto.
 - part fr.
 - exact es.
 - exact eh.
Qed.
Theorem conversion:branch TypingProgram.conversion.
Proof.
 intros G p a w src req;pose(t:={|origin:=src;request:=req|});pose(S:=services src);pose(F:=funds S).
 pose(left:=recursive src 1 _ _ eq_refl);pose(fr:=context t).
 eapply(ScopedShift.shifted G(bank p)(a 0)(w 1)(a 3)_ (base _ _ F)ltac:(part fr)(Resources.source _ (bank p) _ _ _ F left)).
 intros J f m T' sh sc;rewrite changed_output by (cbn;auto 8).
 pose(tt:=moved _ _ _ _ _ _ _ m t);pose(ss:=origin tt);pose(A:=services ss);pose(cs:=context tt).
 pose(aa:=mapped(rn f)a);pose(pp:=mapped(rn f)p);pose(ww:=mapped(rn f)w).
 pose(cl:=LabelViews.conversion J _ _ (aa 3)(aa 4)(aa 5)(aa 6)(ww 4)(donor_labels A)(marks tt)).
 pose(child:=recursive ss 0 _ _ eq_refl);pose(I:=earlier ss 0 _ eq_refl).
 pose(next:=WalkCalls.invoke J pp(regs[aa 0;aa 1;aa 2;aa 5;aa 7;aa 3;aa 8])(ww 1)(ww 2)(ww 3)(ww 4)(ww 5)(ww 6)T'
 A I(Workspace.field _ _ _ _ _ 0 child)cs cl(subject tt)(labels tt)sh).
 eapply(Conversion.step J(bank pp)(pp 14)(pp 15)(aa 0)(ww 2)(ww 3)(ww 5)(ww 6)(aa 8)(ww 1)
 (aa 3)(aa 4)T'(ww 7)(aa 5)(aa 6)(aa 9)(aa 10)(funds A)(receiver_labels A)(label_room A)).
 - exact(Workspace.field _ _ _ _ _ 3(source_row ss)).
 - collect;apply(fits tt);cbn[In coordinates TypingInduction.regs WeakRows.head head_row nth snd TypingProgram.typing];tauto.
 - part cs.
 - exact sh.
 - exact(classifier tt).
 - exact(recursive ss 1 _ _ eq_refl).
 - exact(recursive ss 2 _ _ eq_refl).
 - exact(recursive ss 3 _ _ eq_refl).
 - exact next.
Qed.
Print Assumptions variable.
Print Assumptions conversion.
