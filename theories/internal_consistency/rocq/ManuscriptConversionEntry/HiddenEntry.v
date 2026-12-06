(** Recover the full hidden classifier and the active operand erasure from
    the reached request. The cutoff is the physical w2. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptDeletionConversion Require Case Hidden Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptReachInduction Require State.
From ManuscriptRetainedChain Require Reached.
From ManuscriptConversionEntry Require View.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma compose G p a w C z f g:
 Case.entry G(act g(act f p))(act g(act f a))(act g(act f w))C z=
 Case.entry G(act(fun i=>g(f i))p)(act(fun i=>g(f i))a)(act(fun i=>g(f i))w)C z.
Proof. unfold Case.entry;rewrite View.machine_comp;unfold Invariant.cut,LookupBanks.rows,Invariant.bank,mapped;
 cbn [Nat.add];repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Theorem open_at G p a w Z(s:Reached.site G p(View.head a)w)(kids:View.kids G p a)
 (use:forall J f,moves G J f->forall C z,Case.entry J(act f p)(act f a)(act f w)C z->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct(Six.resources _ _ _ (Reached.ambient s))as [[ready widths] extra].
 pose(D:=View.packet _ _ _ _ s kids).
 eapply(State.live _ conversion G p a w Z extra ready widths (Reached.fixed s)
  (and_right _ _ _(Reached.service s))(and_left _ _ _(Reached.service s))).
 intros J f m z active.
 pose(D1:=Case.move _ _ _ _ _ _ m D).
 pose proof(m _ ready)as installed;rewrite Bank.ready_ren in installed.
 pose(paid:=Bank.charge _ _ _ _ _ installed D1 active).
 eapply(Hidden.compute J _ _ _ z _ D1 paid);intros K g mv C site.
 rewrite compose in site;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)C(rn g z)site).
Qed.
Print Assumptions open_at.
