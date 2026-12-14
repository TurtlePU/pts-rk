(** Physical conversion child, its deletion request and scope transport. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptDeletionWalk Require Rules Abstraction Child.
From ManuscriptDeletionConversion Require Case Assemble.
From ManuscriptApplicationEntry Require View.
From ManuscriptRetainedChain Require Reached.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition head:=Rules.coords conversion.
Definition fields(a:env):=[a 3;a 4;a 5;a 6].
Definition state w C h:=Child.priced(Assemble.args w C)(Succ(w 14))h.
Definition kids G p a:=premises G(p 1)(Succ(p 0))(recursive_rows conversion a).
Definition packet G p a w (s:Reached.site G p(head a)w)(k:kids G p a):Case.packet G p a w:=
 (Reached.fixed s,and_left _ _ _(Reached.service s),k,Reached.fits s).
Lemma parent_move G J f p a w (m:moves G J f)(s:Reached.site G p(head a)w):
 Reached.site J(act f p)(head(act f a))(act f w).
Proof. eapply(ManuscriptApplicationEntry.View.align _ _ _ _ _ _ (Reached.move _ _ _ _ _ _ m s));
 [intros;apply Abstraction.head_ren;cbn;auto 8|reflexivity]. Qed.
Lemma kids_move G J f p a(m:moves G J f)(k:kids G p a):kids J(act f p)(act f a).
Proof. pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m k)as v;rewrite WeakRows.child_ren in v by(cbn;auto 8);exact v. Qed.
Lemma machine_comp p f g:Case.machine(act g(act f p))=Case.machine(act (fun i=>g(f i))p).
Proof. unfold Case.machine,mapped;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
