(** Fixed source and receiving services shared by all deletion calls. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticDigitSubstitution.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptDeletionWalk Require Import Invariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Fixpoint together(xs:list formula):=match xs with []=>Eq Zero Zero|a::t=>And a(together t)end.
Definition limits(p:RoundLogic.env):=let b:=bank p in [
 Le(ArithmeticScopeCarrier.scope_limit(b 0))(b 2);Le(ArithmeticRawSubstitutionModelSyntax.target(b 2))(b 4);
 Le(b 2)(b 4);Le(ArithmeticScopeCarrier.scope_limit(b 4))(b 6);Le(ArithmeticShiftEnvelopes.limit(b 6))(b 8);
 Le(ArithmeticSubstitutionTransportCarrier.limit(b 8))(b 10);Le(Workspace.price(b 8))(b 10)].
Definition receivers(p:RoundLogic.env):=[
 TypingProgram.model(p 14)(p 13)(Succ(p 12))(p 15);CertificateLabels.model(p 16)(p 17);
 CertificateLabels.model(p 18)(p 19);Rewrite.table(p 23)(p 24);
 Le(Workspace.price(p 22))(p 14);Le(Workspace.price(p 22))(p 16);Le(it 256(p 21))(p 23);
 Le(p 12)(p 22);Le(it 32(p 21))(p 22);Le(p 25)(p 22);Le(p 0)(p 14);Le(it 32(p 21))(p 25);Le(p 12)(p 25)].
Definition fixed p:=And(together(map(LookupBanks.old(bank p))[0;2;4;6;8;10]))
 (And(together(limits p))(together(receivers p))).
Lemma fixed_sub p s:subst_formula s(fixed p)=fixed(mapped(subst_term s)p).
Proof. unfold fixed,limits,receivers;cbn[together map subst_formula].
 unfold LookupBanks.old,Workspace.price,TypingProgram.model,CertificateLabels.model;
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,Rewrite.table_sub,
 !ArithmeticScopeCarrier.scope_limit_subst,ArithmeticRawSubstitutionModelSyntax.target_subst,
 ArithmeticShiftEnvelopes.limit_subst,ArithmeticSubstitutionTransportCarrier.limit_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma project G xs i A(n:nth_error xs i=Some A)(h:derives G(together xs)):derives G A.
Proof. revert i n;induction xs as [|a t I];intros [|i] n;try discriminate;[injection n as <-;exact(and_left _ _ _ h)|
 exact(I(and_right _ _ _ h)i n)]. Qed.
Definition receiver G p i A(n:nth_error(receivers p)i=Some A)(h:derives G(fixed p)):derives G A:=
 project G _ i A n(and_right _ _ _(and_right _ _ _ h)).
Definition raw_banks G p(h:derives G(fixed p)):LookupBanks.banks G(bank p).
Proof.
 pose(L:=and_left _ _ _(and_right _ _ _ h));constructor.
 - intros i member. set(xs:=map(LookupBanks.old(bank p))[0;2;4;6;8;10]).
   refine(project _ xs (Nat.div2 i) _ _ (and_left _ _ _ h)).
   cbn in member;intuition subst;reflexivity.
 - exact(project _ (limits p)0 _ eq_refl L).
 - exact(project _ (limits p)1 _ eq_refl L).
 - exact(project _ (limits p)2 _ eq_refl L).
 - exact(project _ (limits p)3 _ eq_refl L).
 - exact(project _ (limits p)4 _ eq_refl L).
 - exact(project _ (limits p)5 _ eq_refl L).
 - exact(project _ (limits p)6 _ eq_refl L).
Defined.
