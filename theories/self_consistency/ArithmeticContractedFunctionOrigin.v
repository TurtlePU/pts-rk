(** For a function returned by a genuine contracting pass, its two
    component grades were present on one of the two actual inputs to that
    contraction. The two inputs can have independent head flags. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRankedSweepBeta ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource
 ArithmeticUniformContractumSupply ArithmeticWorkerLambdaOrigins ArithmeticRankedSubstitutionSupply ArithmeticSourceModelWitnesses.
Module ArithmeticContractedFunctionOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation live:=ArithmeticWorkerLambdaOrigins.live.
Local Abbreviation answer:=ArithmeticWorkerLambdaOrigins.answer.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation lam:=(binary TLam).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition live_inputs G p old s d r P (F:frame G p old s d r P)(A:derives G (aligned s r)):derives G (live p (worker p s r d)).
Proof.
 destruct F as [m f tests pr pd raw op sc dst left right lam0].
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ lam0))) as bod.
 apply and_intro;[exact m|apply and_intro;[|eapply and_left;exact right]].
 apply and_intro;[|exact (and_right _ _ _ bod)];eapply ArithmeticFactTransport.transport;[|eapply and_left;exact bod];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_right;exact A].
Qed.
Theorem trace G p old s d r P C l h B u al bl ag bg dom ah bh (F:frame G p old s d r P)(A:derives G (aligned s r))
 (C0:derives G (cert (worker p s r d) C l h))(D:derives G (Eq (r 9)(lam B u)))
 (V:derives G (view p d (s 1) B u l (s 10) al bl ag bg dom ah bh)):derives G (answer p (worker p s r d) dom bg).
Proof.
 eapply (ArithmeticWorkerLambdaOrigins.trace G p (worker p s r d) P C B u l (s 10));
 [eapply ArithmeticRankedSweepBeta.lower;[exact (ArithmeticUniformSweepBetaSource.inputs G p old s d r P F)|eapply and_left;exact (ArithmeticUniformSweepBetaSource.prices G p old s d r P F)|exact A]|
 exact (live_inputs _ _ _ _ _ _ _ F A)|get C0|get C0|exact D|exact V].
Qed.
End ArithmeticContractedFunctionOrigin.
Print Assumptions ArithmeticContractedFunctionOrigin.trace.
