(** The actual callee classifier retains its free-variable grades through
    the substitution at a physical firing. The output presents the literal
    raw and decorated copy on the same label as the predecessor-rank row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticTypedGuardedContractum
 ArithmeticUniformStampObservers ArithmeticOffsetShiftEnvelopes ArithmeticStampCopyGuardedSource ArithmeticUniformSweepBetaSource
 ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSelectedObserver ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticOccurrenceCopyDescent ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticTypedContractumDeclarations.
Module ArithmeticFusedSelectedClassifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation marked:=ArithmeticFusedSymbolicClassifierStamp.marked. Local Abbreviation run:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots. Local Abbreviation output:=ArithmeticFusedSelectedObserver.output.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sets:=ArithmeticSelectedStampStorage.size.
Local Abbreviation orig:=ArithmeticStampCopyGuardedSource.origins.
Definition owners X (p:fs) (i:nat):=match i with
 |0=>sets(obs X)|1=>selections X|2=>syntax_bound(obs X)|3=>syntax_table(obs X)|4=>binders X
 |5=>guard p|6=>p 9|7=>ArithmeticOffsetShiftEnvelopes.limit(p 1)|8=>p 6|_=>p 10 end.
Definition sources G X D A B i l h p s r old d P new W R C T
 (M:derives G (ready X))(site:frame G p old s d r P)(body:derives G (marked X (s 1)D A B i l h)):
 derives G (orig (slots X p s r d B l h new W R C T)(owners X p)).
Proof.
 apply and_intro.
 - exact (ArithmeticTypedGuardedContractum.guarded G X (Succ(s 1)) _ B Zero l h M (and_left _ _ _ body)).
 - exact (and_right _ _ _ (ArithmeticUniformSweepBetaSource.origins G p old s d r P site)).
Defined.
Theorem at_firing G X D A B i l h p s r old d P before new extra Z
 (M:derives G (ready X))(site:frame G p old s d r P)(body:derives G (marked X (s 1)D A B i l h))
 (domain:derives G (Eq i (s 7)))(physical:run G (s 1) B (r 6) before new)
 (go:forall W R C T,output G (slots X p s r d B l h new W R C T)(owners X p) extra Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicClassifierRank.family_at G X D A B i l h p s r old d P before new Z M site body domain physical).
 intros J f W R C T F m src;pose (q:=slots X p s r d B l h new W R C T).
 eapply (ArithmeticFusedSelectedObserver.allocate J (act f q)(act f(owners X p)) F (rn f extra)(rn f d));[exact src| |reflexivity|apply reflexive|].
 - pose proof (m _ (sources G X D A B i l h p s r old d P new W R C T M site body)) as parents.
   rewrite ArithmeticStampCopyGuardedSource.origins_ren in parents;exact parents.
 - exact (ArithmeticFusedSelectedObserver.carry G q (owners X p) extra Z J f m (go W R C T)).
Qed.

Definition box (s:fs) C (i:nat):=match i with 0=>s 13|1=>s 14|2=>ArithmeticStampCopySupply.copy_cap s|_=>C end.
Definition occurrence G p s o extra C l h (S:ArithmeticFusedSelectedObserver.packet G p s o extra C l h):
 derives G (And (ArithmeticOccurrenceCopyDescent.models (box s C))
   (ArithmeticOccurrenceCopyDescent.move (box s C)(s 34)(s 17)(s 11)(s 30)(s 31)(s 36)l)).
Proof.
 destruct S as [_ _ _ _ _ M op cp _];apply and_intro;apply and_intro.
 - exact M.
 - eapply and_left;exact cp.
 - exact op.
 - eapply and_left;eapply and_right;exact cp.
Defined.
Definition selected G p s o extra C l h i g (S:ArithmeticFusedSelectedObserver.packet G p s o extra C l h)
 (before:derives G (ArithmeticGuardedContractumAmbient.premise s o i g)):
 derives G (ArithmeticSelectedStampProgram.selected (p 9)(guard p)(s 26)i(s 36)l g).
Proof.
 eapply ArithmeticTypedContractumDeclarations.choose;[|exact before].
 eapply and_right;exact (ArithmeticFusedSelectedObserver.observed _ _ _ _ _ _ _ _ S).
Defined.
End ArithmeticFusedSelectedClassifier.
Print Assumptions ArithmeticFusedSelectedClassifier.at_firing.
Print Assumptions ArithmeticFusedSelectedClassifier.selected.
