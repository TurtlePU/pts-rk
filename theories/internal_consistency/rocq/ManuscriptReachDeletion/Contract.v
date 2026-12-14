(** Delete the newest binder in the scheduled tables. The same proof key
    types the actual substituted subject and supplies its rewritten labels. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptCompactHit Require Prepared.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptReachRoot Require Layout Test Entry.
From ManuscriptReachOperand Require Guard Root Standalone.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachInduction Require State Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).

Definition proof (p a:env) q := And
 (CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)(a 0)(a 1)(a 2)q(a 13)(a 14)(a 15)(a 9))
 (Rewrite.row(p 23)(p 24)(p 20)(a 10)(a 5)q).
Definition written (p a:env) := BEx(p 14)(proof(mapped shift_term p)(mapped shift_term a)(Var 0)).
Lemma written_ren p a f : rename_formula f(written p a) = written(act f p)(act f a).
Proof.
 unfold written,BEx,proof,Rewrite.row;cbn [rename_formula];rewrite Result.pair_ren,fact_rename.
 cbn [map rename_term lift_rename];unfold mapped;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity.
Qed.

Theorem use G p next a (tables:Prepared.bank G p next) (layout:derives G(Geometry.frame p))
 (check:Test.checked G p a) (held:derives G(Guard.at_wire p(a 0)(a 11))):
 derives G(written p a).
Proof.
 destruct check as [judgment inputs fits payment].
 eapply(Endpoint.at_request G p next(Layout.coords a)(Layout.request p a)
   tables layout judgment(eq_reflexivity _ _)fits);[rewrite State.literal|exact inputs].
 exact(and_intro _ _ _ held payment).
Qed.

Lemma body_ren p a f : rename_formula f(Layout.body p a) = Layout.body(act f p)(act f a).
Proof.
 unfold Layout.body;rewrite Result.pair_ren;unfold TypingProgram.extend;
 cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma operand_ren p a f : rename_formula f(Layout.operand p a) = Layout.operand(act f p)(act f a).
Proof. apply Result.pair_ren. Qed.

Theorem from_rows G p next a (tables:Prepared.bank G p next) (layout:derives G(Geometry.frame p))
 (window:le G(p 20)(p 21)) (body:derives G(Layout.body p a))
 (old:derives G(Entry.old_operand p a))(operand:derives G(Layout.operand p a))
 (subject:derives G(Entry.raw_cut p(a 11)(a 6)(a 13)))
 (marks:derives G(Entry.raw_cut p(a 12)(a 7)(a 14)))
 (family:derives G(Entry.raw_cut p(a 11)(a 8)(a 15))):derives G(written p a).
Proof.
 eapply(Standalone.start G p next _ _ _ _ _ _ _ _ tables old).
 intros J f m P K;cbv zeta;intros installed held. rewrite written_ren.
 pose(b:=Root.install(act f p)P K). pose(x:=act f a).
 change(derives J(written b x)). apply(use J b(rn f next)x installed).
 - pose proof(m _ layout)as frame;rewrite Geometry.frame_ren in frame. exact frame.
 - apply(Entry.from_compact J b(rn f next)x installed(m _ window)).
   + pose proof(m _ body)as h;rewrite body_ren in h;exact h.
   + pose proof(m _ old)as h;unfold Entry.old_operand,typed in h;rewrite fact_rename in h;exact h.
   + pose proof(m _ operand)as h;rewrite operand_ren in h;exact h.
   + pose proof(m _ subject)as h;unfold Entry.raw_cut in h;rewrite fact_rename in h;exact h.
   + pose proof(m _ marks)as h;unfold Entry.raw_cut in h;rewrite fact_rename in h;exact h.
   + pose proof(m _ family)as h;unfold Entry.raw_cut in h;rewrite fact_rename in h;exact h.
 - exact held.
Qed.
Print Assumptions use.
Print Assumptions from_rows.
