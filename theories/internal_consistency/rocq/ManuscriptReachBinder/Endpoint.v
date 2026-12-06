(** Open both semantic witnesses at one extension of the requesting proof.
    The classifier and the declaration erasure keep the actual bank rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticShiftOutputSyntax ArithmeticSourceStageSelection ArithmeticDomainSyntax.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptDeletionWalk Require Import Invariant AbstractionView LambdaRule.
From ManuscriptDeletionWalk Require FamilyCut.
From ManuscriptReachBinder Require Inputs Site.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(RoundLogic.mapped(rn f)).

Lemma move_site G J f p a w t (m:moves G J f)(site:Site.declaration G p a w t):
 Site.declaration J(act f p)(act f a)(act f w)(act f t).
Proof.
 pose(s:=SurvivorStep.move_site _ _ _ _ _ _ _ _ _ _ _ _ m site).
 destruct s;constructor;assumption.
Qed.

Lemma read_shift G W R n A Z
 (row:derives G(ArithmeticShiftOutputSyntax.certificate W R n Zero A))
 (use:forall J f,moves G J f->forall A',derives J(fact(rn f R)(Succ(rn f W))Shift[Zero;rn f A;A'])->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact row|];match goal with |-derives (?B::?J) _=>
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G B)(Var 0)(and_right _ _ _(and_right _ _ _(here J B))))end.
Qed.

Theorem with_inputs G p a w t v Z
 (old:derives G(Inputs.old_six p))(packet:LambdaRule.packet G p a w)
 (fund:Inputs.funding G p w v)(actual:derives G(AbstractionView.shifts p a w t))
 (use:forall J f,moves G J f->forall y A',
  Site.declaration J(act f p)(act f a)(act f w)(act f t)->
  derives J(fact(rn f(p 15))(Succ(rn f(p 14)))Code[rn f(w 1);rn f(t 0);y])->
  derives J(LookupBanks.rows(bank(act f p))8 Shift[Zero;rn f(w 7);A'])->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 destruct(Site.derive _ _ _ _ _ _ old packet fund actual)as [[s c]h].
 eapply(FamilyCut.read _ _ _ _ _ _ c);intros J f m y code.
 pose proof(m _ h)as sh;unfold Site.classified in sh;rewrite ArithmeticShiftOutputSyntax.certificate_rename in sh.
 eapply(read_shift _ _ _ _ _ _ sh);intros I g l A' ty.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(j:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m l).
 apply(use I _ j(rn g y)A').
 - exact(move_site _ _ _ _ _ _ _ j s).
 - pose proof(l _ code)as C;rewrite ErasureFunctionViews.erases_ren in C.
   unfold erases in C;rewrite !rename_term_comp in C;exact C.
 - rewrite !rename_term_comp in ty;exact ty.
Qed.
Print Assumptions with_inputs.
