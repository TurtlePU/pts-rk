(** A single open tape start from independent raw/cap/label and typing
    carriers. Promote the closed certificate before choosing the common raw
    receiver, so its size also pays for the physical cap and label replay. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticStandardProgressSetup
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPositiveMonotonicity ArithmeticModelCarrier.
From ManuscriptArithmeticTyping Require GradeInduction TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptProbeTelescope Require ProbeSetup ProbeAllocation ClosedProbe.
From ManuscriptProbeSeed Require Seed SeedRoom SeedAllocation.
From ManuscriptSeedEntry Require Export Join.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Lemma budget_ren z f:rn f(budget z)=budget(rn f z).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Local Lemma promoted G z H W0 R0 W R V D L K c s h c0
 (M:derives G(SeedAllocation.source z W R V D L K c s h c0))(w:derives G(Le W0 z))
 (raw:derives G(model W0 R0(Succ W0)))(six:derives G(TypingProgram.model z R0(Succ W0)H))
 (old:derives G(ClosedProbe.closed z H c s)):derives G(packet(budget z)c s h c0).
Proof.
 pose proof(ProbeAllocation.from_typing _ _ _ _ _ _ _ _ _ _ _ _ raw six old)as job.
 eapply(ProbeAllocation.use _ _ _ _ _ _ _ _ job);intros J f N P T move n p t ready.
 rewrite packet_ren,budget_ren.
 pose(b:=rn f z);pose(w0:=rn f W0);pose(X:=ProbeSetup.receiver b w0).
 pose proof(move _ M) as src;rewrite SeedAllocation.source_ren in src.
 pose proof(move _ old)as original;rewrite ClosedProbe.closed_ren in original.
 pose proof(ClosedProbe.at_receiver _ _ _ _ ready original)as Y.
 pose proof(SeedAllocation.at_probe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src ready
  (ArithmeticAdditionCancellation.extend_right _ b w0))as seed.
 pose(funded:=reserve J b w0 (move _ w)).
 pose(tables:=and_left _ _ _ (and_left _ _ _ ready)).
 eapply(finish J (budget b)X P T);[|exact(transitive _ _ _ _ p funded)|exact(transitive _ _ _ _ t funded)| |take tables|exact Y|exact seed].
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 8)|exact funded].
 - exact(transitive _ _ _ _ (ProbeSetup.capacity_room J b w0 X(reflexive _ _)) funded).
Qed.
Local Lemma copy_typing G V H z T W R c s (bound:derives G(Le V z))
 (old:derives G(TypingProgram.model V R(Succ W)H))(new:derives G(TypingProgram.model z R(Succ W)T))
 (row:derives G(ClosedProbe.closed V H c s)):derives G(ClosedProbe.closed z T c s).
Proof. eapply(Bank.copy_fact _ TypingProgram.program V z R R(Succ W)(Succ W)H T);
 [exact bound|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact old|exact new|exact row]. Qed.
Theorem at_width G z V0 H0 W0 R0 W R V D L K c s h c0
 (M:derives G(SeedAllocation.source z W R V D L K c s h c0))(v:derives G(Le V0 z))(w:derives G(Le W0 z))
 (raw:derives G(model W0 R0(Succ W0)))(six:derives G(TypingProgram.model V0 R0(Succ W0)H0))
 (old:derives G(ClosedProbe.closed V0 H0 c s)):derives G(packet(budget z)c s h c0).
Proof.
 eapply ex_elim;[exact(TypingProgram.build G z R0(Succ W0))|].
 match goal with |-derives (?A::?J) _=>pose(m:=fun F (d:derives G F)=>under J A _ (renaming _ _ S d));
 pose(new:=and_right _ _ _(here J A)) end.
 unfold shift_formula;rewrite packet_ren,budget_ren.
 eapply(promoted _ (sh z)(Var 0)(sh W0)(sh R0)(sh W)(sh R)(sh V)(sh D)(sh L)(sh K)).
 - pose proof(m _ M)as d;rewrite SeedAllocation.source_ren in d;exact d.
 - exact(m _ w).
 - pose proof(m _ raw)as d;rewrite model_rename in d;exact d.
 - exact new.
 - pose proof(m _ six)as s0;rewrite TypingViews.model_ren in s0.
   pose proof(m _ old)as d;rewrite ClosedProbe.closed_ren in d.
   exact(copy_typing _ _ _ _ _ _ _ _ _ (m _ v) s0 new d).
Qed.
Definition total V0 W0 W V L:=Add V0(Add W0(SeedAllocation.base W V L)).
Theorem construct G V0 H0 W0 R0 W R V D L K c s h c0
 (raw0:derives G(model W0 R0(Succ W0)))(six:derives G(TypingProgram.model V0 R0(Succ W0)H0))
 (closed:derives G(ClosedProbe.closed V0 H0 c s))
 (raw:derives G(model W R(Succ W)))(caps:derives G(DegreeCaps.table V W R D))
 (labels:derives G(CertificateLabels.model L K))(inputs:derives G(Seed.input W R V D L K c s h c0)):
 derives G(packet(budget(total V0 W0 W V L))c s h c0).
Proof.
 pose(seed:=SeedAllocation.provided _ _ _ _ _ _ _ _ _ _ _ raw caps labels inputs).
 assert(base:derives G(Le(SeedAllocation.base W V L)(total V0 W0 W V L))) by
 (eapply transitive with(t:=Add W0(SeedAllocation.base W V L));apply ArithmeticDigitBounds.extend_left).
 apply(at_width _ _ V0 H0 W0 R0 W R V D L K);[|apply ArithmeticAdditionCancellation.extend_right| |exact raw0|exact six|exact closed].
 - apply and_intro;[exact raw|apply and_intro;[exact caps|apply and_intro;[exact labels|]]].
   repeat first[exact inputs|solve[eapply transitive;[|exact base];take seed]|apply and_intro].
 - eapply transitive with(t:=Add W0(SeedAllocation.base W V L));[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem total_height G V0 W0 W V L z (a:derives G(Le V0 z))(b:derives G(Le W0 z))(c:derives G(Le W z))
 (d:derives G(Le V z))(e:derives G(Le L z)):derives G(Le(budget(total V0 W0 W V L))(it 1298 z)).
Proof.
 change(derives G(Le(it 1290(total V0 W0 W V L))(it 1290(it 8 z))));apply ArithmeticTermTowerBounds.monotone.
 pose(v:=fun j=>nth j [V0;W0;W;V;L]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(total(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)) G v z
 ltac:(intros [|[|[|[|[|i]]]]];first[assumption|destruct i;apply zero]))as H;exact H.
Qed.
Print Assumptions at_width.
Print Assumptions construct.
Print Assumptions total_height.
