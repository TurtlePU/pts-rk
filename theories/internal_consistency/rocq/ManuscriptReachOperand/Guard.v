(** The donor tables are parameters of the walk. Each request carries the
    erasure of its active full operand at the shortened telescope depth. *)
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticTermTowerBounds ArithmeticNaturalTotality ArithmeticDigitSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptDeletionInitial Require Initial.
From ManuscriptDeletionConversion Require OperandDonor Bank.
From ManuscriptCompactHit Require Active.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation width:=OperandDonor.width.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.

Definition tables (p:env):=And (model (width p) (p 31) (Succ(width p)))
 (TypingProgram.model (width p) (p 31) (Succ(width p)) (p 32)).
Definition at_wire (p:env) n u:=And (tables p)
 (And (Le n (Succ(p 0))) (Initial.initialized p (p 32) n u)).
Definition at_request p (x w:env):=at_wire p (w 1) (w 5).

Lemma width_sub p f:st f(width p)=width(mapped(st f)p).
Proof. unfold width,Donor.width,Workspace.price,Rebase.ceiling,Storage.exponent.
 rewrite ArithmeticTermTowerBounds.iterate_subst;cbn[st];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.

Lemma initialized_sub p K n u f:subst_formula f(Initial.initialized p K n u)=
 Initial.initialized(mapped(st f)p)(st f K)(st f n)(st f u).
Proof.
 unfold Initial.initialized;rewrite !Initial.body;unfold BEx;cbn[subst_formula].
 rewrite Donor.paired_sub;cbn[st lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift,width_sub;reflexivity.
Qed.
Lemma sub p x w f:subst_formula f(at_request p x w)=
 at_request(mapped(st f)p)(mapped(st f)x)(mapped(st f)w).
Proof.
 unfold at_request,at_wire,tables,TypingProgram.model;cbn[subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,initialized_sub,width_sub;reflexivity.
Qed.
Lemma ren p x w f:rename_formula f(at_request p x w)=
 at_request(mapped(rn f)p)(mapped(rn f)x)(mapped(rn f)w).
Proof. unfold at_request,at_wire,tables;cbn[rename_formula];rewrite model_rename,model_ren,
 Initial.initialized_ren,OperandDonor.width_ren;reflexivity. Qed.
Lemma small p x w:bounded(at_request p x w).
Proof.
 apply bounded_and;[apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|
 apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded]|].
 apply bounded_and;[apply bounded_le|]. apply bounded_ex.
 apply bounded_and;[apply bounded_and;[apply fact_bounded|apply bounded_le]|apply bounded_and;apply bounded_le].
Qed.
Theorem use G p x w Z(ready:derives G(Bank.ready p))(guard:derives G(at_request p x w))
 (go:forall J f,moves G J f->forall y,Bank.live J(mapped(rn f)p)(mapped(rn f)w)y->
 derives J(rename_formula f Z)):derives G Z.
Proof. exact(Active.use _ p w (p 31)(p 32) _ ready (and_left _ _ _(and_left _ _ _ guard))
 (and_right _ _ _(and_left _ _ _ guard))(and_left _ _ _(and_right _ _ _ guard))
 (and_right _ _ _(and_right _ _ _ guard))go). Qed.
Print Assumptions sub.
Print Assumptions small.
Print Assumptions use.
