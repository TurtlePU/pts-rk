(** Pair the typed open application with the two very same seed wires in a
    single raw bank, then bind the eight numerical bank fields. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticFiniteSetActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require GradeInduction TypingProgram TypingViews HeadFacts.
From ManuscriptProbeTelescope Require ProbeSetup ProbeAllocation ClosedProbe WeakState.
From ManuscriptProbeSeed Require Seed SeedRoom SeedAllocation.
From ManuscriptProbeEntry Require ProbeApplication ProbeRaw.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptSeedEntry Require Export OpenState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term. Local Abbreviation up:= (rn (fun i=>2+i)).
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Definition typed X T c s:=GradeInduction.typed X T(Succ Zero)HeadFacts.probe_types HeadFacts.probe_grades
 (OpenState.proof c s)(OpenState.term s)ProbeRaw.fresh Zero.
Lemma typed_ren X T c s f:rename_formula f(typed X T c s)=typed(rn f X)(rn f T)(rn f c)(rn f s).
Proof. unfold typed,GradeInduction.typed;rewrite fact_rename;cbn [map];rewrite proof_ren,term_ren;reflexivity. Qed.
Local Lemma twice t:sh(sh t)=up t.
Proof. unfold shift_term;rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma seed_block U P X c s h c0:SeedAllocation.result U P X c s h c0=
 ArithmeticBoundedQuantifierBlocks.exists_block 2(cap X)
 (SeedAllocation.entry(up U)(up P)(up X)(Var 1)(Var 0)(up c)(up s)(up h)(up c0)).
Proof. unfold SeedAllocation.result,SeedAllocation.labelled;cbn [ArithmeticBoundedQuantifierBlocks.exists_block];rewrite !twice;reflexivity. Qed.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Lemma put G b X P T B J c s h c0 (x:derives G(Le X b))(p:derives G(Le P b))(t:derives G(Le T b))
 (d:derives G(Le B b))(j:derives G(Le J b))(M:derives G(TypingProgram.model X P(Succ X)T))
 (Y:derives G(typed X T c s))(E:derives G(SeedAllocation.entry X P X B J c s h c0)):
 derives G(packet b c s h c0).
Proof.
 pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _ E)))as rows.
 apply(pack _ _ (bank X P T B J));[intros [|[|[|[|[|[|[|[|i]]]]]]]] L;first[assumption|lia]|].
 apply and_intro.
 - apply and_intro;[take E|apply and_intro;[exact M|apply and_intro;take E]].
 - apply and_intro;[apply and_intro;[apply and_intro;[exact Y|take rows]|take rows]|apply and_intro;take rows].
Qed.
Lemma finish G b X P T c s h c0 (x:derives G(Le X b))(p:derives G(Le P b))(t:derives G(Le T b))
 (room:derives G(Le(cap X)b))(M:derives G(TypingProgram.model X P(Succ X)T))(Y:derives G(typed X T c s))
 (E:derives G(SeedAllocation.result X P X c s h c0)):derives G(packet b c s h c0).
Proof.
 rewrite seed_block in E;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact E].
 unfold ArithmeticQuantifierBlocks.raise;rewrite packet_ren.
 match goal with |- derives (?A::_) _=>pose(m:=fun F (D:derives G F)=>under _ A _ (ArithmeticBoundedQuantifierBlocks.push 2(cap X)G F D)) end.
 eapply(put _ _ (up X)(up P)(up T)(Var 1)(Var 0));[exact(m _ x)|exact(m _ p)|exact(m _ t)| | | | |apply here].
 - eapply transitive;[apply under,ArithmeticClauseAssignments.variable_bound;lia|exact(m _ room)].
 - eapply transitive;[apply under,ArithmeticClauseAssignments.variable_bound;lia|exact(m _ room)].
 - pose proof(m _ M)as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite TypingViews.model_ren in r;exact r.
 - pose proof(m _ Y)as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite typed_ren in r;exact r.
Qed.
Print Assumptions finish.
