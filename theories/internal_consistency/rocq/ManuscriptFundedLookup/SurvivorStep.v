(** Recover the declaration action in scratch from its scoped operands.
    All output endpoints are those of the caller's original tape. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require SurvivorData SurvivorBank Tape.
From ManuscriptPassTelescope Require LookupBanks Survivors SurvivorLift.
From ManuscriptCutTip Require Scoped Step.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticContextSuccessorView ArithmeticContextSerialization ArithmeticScopeSerialization
 ArithmeticSubstitutionModelRecovery ArithmeticShiftModelRecovery ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation r:=LookupBanks.rows. Local Abbreviation md:=LookupBanks.model_at.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation n:=SurvivorData.n.
Local Ltac slot:=cbn;tauto.
Local Ltac get H j:=SurvivorBank.get_at H j.
Definition copy G e p op xs (b:derives G(SurvivorBank.facts e p))(f:derives G(fact(e 6)(Succ(e 5))op xs)):derives G(r p 10 op xs).
Proof. exact(ArithmeticModelCarrier.original_fact G _ _ _ _ op xs ltac:(get b 15)ltac:(get b 14)ltac:(get b 5)f). Defined.
Lemma clock G p i:derives G(Eq(n p(Succ i))(Succ(n p i))).
Proof. apply arithmetic,addition_successor. Qed.
Definition account_equal G W R i m n' u (eq:derives G(Eq m n'))(a:derives G(Scoped.account W R i m u)):
 derives G(Scoped.account W R i n' u).
Proof. apply and_intro;[eapply left_equality;[exact eq|exact(and_left _ _ _ a)]|].
 apply and_intro;[exact(and_left _ _ _(and_right _ _ _ a))|].
 eapply two_equal;[exact eq|apply eq_reflexivity|exact(and_right _ _ _(and_right _ _ _ a))]. Qed.
Lemma lift G e p v i x y (b:derives G(SurvivorBank.facts e p))(cap:derives G(Le(Succ i)(e 1)))
 (edge:derives G(CutSpine.link true e v i x y))(a:derives G(Scoped.account(p 0)(p 12)i(n p i)(v 4))):
 derives G(Scoped.account(p 0)(p 12)(Succ i)(n p(Succ i))(v 9)).
Proof.
 pose(parts:=and_right _ _ _ edge);pose(sh:=copy _ _ _ Shift _ b ltac:(get parts 7)).
 pose(inc:=LookupBanks.zw _ _ (SurvivorBank.unpack _ _ _ b)).
 eapply account_equal;[apply ArithmeticEquality.symmetry,clock|].
 exact(Scoped.binder G(p 0)(p 12)(p 10)(p 11)i(n p i)(v 4)(v 9) ltac:(get b 13) ltac:(get b 5)
    (transitive _ _ _ _ ltac:(get b 18) inc)(transitive _ _ _ _ cap ltac:(get b 16))a sh).
Qed.
Theorem site G e p v i x y (b:derives G(SurvivorBank.facts e p))(edge:derives G(CutSpine.link true e v i x y))
 (a:derives G(Scoped.account(p 0)(p 12)i(n p i)(v 4)))
 (source:derives G(r p 0 Context[Succ(Succ(n p i));ext(v 1)(v 10)]))
 (destination:derives G(r p 6 Context[Succ(n p i);ext(v 3)(v 11)])):
 ManuscriptPassTelescope.SurvivorStep.site G p(n p i)i(v 1)(v 3)(v 4)(v 9)(v 10)(v 11).
Proof.
 pose(bank:=SurvivorBank.unpack _ _ _ b).
 pose(old:=ArithmeticContextSuccessorView.children G _ _ _ _ _ (md bank 0 ltac:(slot))source).
 pose(new:=ArithmeticContextSuccessorView.children G _ _ _ _ _ (md bank 6 ltac:(slot))destination).
 pose(arg:=and_right _ _ _(and_right _ _ _ a));pose(sc:=and_right _ _ _ old).
 pose(cb:=ltac:(get b 17):derives G(Le(Scoped.width(p 0))(p 2))).
 pose(op:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope _ cb ltac:(get b 13)(md bank 2 ltac:(slot))arg).
 pose(b04:=transitive _ _ _ _(LookupBanks.sc _ _ bank)(LookupBanks.include_scope bank)).
 pose(s4:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope _ b04(md bank 0 ltac:(slot))(md bank 4 ltac:(slot))sc).
 pose(b4Q:=transitive _ _ _ _(LookupBanks.bz _ _ bank)(LookupBanks.zw _ _ bank)).
 pose(sQ:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope _ b4Q(md bank 4 ltac:(slot))(md bank 10 ltac:(slot))s4).
 pose(opQ:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope _ (transitive _ _ _ _(LookupBanks.include_scope bank)b4Q)
    (md bank 2 ltac:(slot))(md bank 10 ltac:(slot))op).
 pose(parts:=and_right _ _ _ edge);pose(sh:=copy _ _ _ Shift _ b ltac:(get parts 7)).
 pose(cut:=copy _ _ _ Substitute _ b ltac:(get parts 6)).
 pose(k:=ArithmeticDigitBounds.extend_left G(p 13)i).
 constructor.
 - exact k.
 - exact(and_left _ _ _ old).
 - exact op.
 - exact(ArithmeticShiftModelRecovery.recover G _ _ _ _ _ _(n p i)Zero(v 4)(v 9) ltac:(get b 13)
   (md bank 8 ltac:(slot))(md bank 10 ltac:(slot))ltac:(get b 18)(LookupBanks.zw _ _ bank)(zero _ _)arg sh).
 - exact s4.
 - exact(ArithmeticSubstitutionModelRecovery.recover G _ _ _ _ (p 2)(n p i)i(v 4)(v 10)(v 11)
    (md bank 10 ltac:(slot))(md bank 4 ltac:(slot))ltac:(get b 19)k sQ opQ cut
    (Workspace.field _ _ _ _ _ 0 op)(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 sc)(LookupBanks.sc _ _ bank))(Workspace.field _ _ _ _ _ 1 op)).
 - exact(ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ (md bank 6 ltac:(slot))(md bank 8 ltac:(slot))ltac:(get b 20)(and_left _ _ _ new)).
 - exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ (md bank 6 ltac:(slot))(md bank 8 ltac:(slot))ltac:(get b 20)(and_right _ _ _ new)).
Qed.
