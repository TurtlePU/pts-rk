(** The recursive passes, actual returned binder, and literal raw beta step
    furnish all numerical and lexical inputs to a fixed-window contraction.
    The two classifier equalities are the remaining degree comparison. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSupply ArithmeticRankedSweepBeta ArithmeticStampGuardCompaction ArithmeticRankedLabelCeiling ArithmeticUniformStampObservers ArithmeticUniformSweepStep ArithmeticUniformSweepNormal ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepFamily ArithmeticUniformLambdaView ArithmeticUniformRankedNodes ArithmeticGuardedContractumCeiling ArithmeticUniformContractumRows ArithmeticUniformContractumSupply ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticStampCopyLexicalWorkspace ArithmeticStampCopyGuardedSource ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepBetaSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation ceiling:=ArithmeticUniformStampObservers.ceiling_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation ready:=ArithmeticUniformSweepFamily.ready.
Local Abbreviation step:=ArithmeticUniformSweepStep.step.
Local Abbreviation parts:=ArithmeticUniformLambdaView.parts.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Definition base (p s r:fs) (i:nat):=match i with
 |0|22=>rank p|1|23=>p 4|2|24=>p 3|3|25=>Succ(p 1)|6=>p 3|7=>p 1
 |11=>r 7|12=>r 8|13=>r 0|14=>r 1|17=>r 6|18=>guards p|19=>p 9
 |20=>limit(p 1)|21=>p 6|30=>r 3|31=>r 11|33=>r 16|35=>s 1|36=>r 9|_=>Zero end.
Definition worker p s r d:=ArithmeticRankedSweepBeta.worker (base p s r) s d.
Definition own (p:fs) (i:nat):=match i with 0|5=>guards p|1|6=>p 9|2|7=>limit(p 1)|3|8=>p 6|_=>p 10 end.
Definition app (s:fs):=binary TApp (s 2) (s 3).
Definition label (s:fs):=app_stamp (s 10) (s 4) (s 5).
Definition lhs (p:fs) old (s:fs) d (r:fs):=ArithmeticUniformSweepNodeFrame.left_step p d (Application old) s (binary TLam (r 2) (r 3)) (r 4) (r 5).
Definition rhs (p:fs) old (s:fs) d (r:fs):=ArithmeticUniformSweepNodeFrame.right_step p d (Application old) s (r 6) (r 7) (r 8).
Definition binder (p s:fs) d (r:fs):=parts p d (s 1) (r 2) (r 3) (r 4) (s 6) (r 10) (r 11) (r 12) (r 13) (r 14) (r 15) (r 16).
Record frame G (p:fs) old s d r P:=Frame {
 observers:derives G (models p);
 family:derives G (ready p P);
 tests:derives G (constraints (Application old) s);
 previous:derives G (Le (s 0) (Succ d));
 paid:derives G (Le d (p 2));
 operation_model:derives G (raw (r 0) (r 1) (Succ(r 0)));
 contract:derives G (check (r 1) (Succ(r 0)) Substitute [Zero;r 6;r 3;r 9]);
 arg_scope:derives G (check (p 3) (Succ(p 1)) Scope [s 1;r 6]);
 dest_scope:derives G (check (p 3) (Succ(p 1)) Scope [s 1;r 9]);
 left:derives G (lhs p old s d r);
 right:derives G (rhs p old s d r);
 returned:derives G (binder p s d r)
}.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition prices G p old s d r P (F:frame G p old s d r P):derives G (And (Le (s 7) d) (Le (s 10) (Succ d))).
Proof.
 destruct F as [m fam t prev D rm co sc dst L R la];eapply (ArithmeticRankedSweepBeta.prices G old s d (r 5) t prev);[get L|].
 eapply (ArithmeticUniformSweepNormal.lambda_flag G (pars p) d (s 1) (r 2) (r 3) (r 4) (s 6) (r 5));[get m|eapply and_left;eapply and_left;exact L].
Defined.
Definition inputs G p old s d r P (F:frame G p old s d r P):ArithmeticRankedSweepBeta.inputs G (base p s r) s P d (r 14) (r 13).
Proof.
 destruct F as [m fam t prev D rm co sc dst L R la];pose proof (and_left _ _ _ R) as arg;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ la))) as body;constructor.
 - get fam.
 - get fam.
 - exact (ArithmeticUniformSweepFamily.argument G p P (s 1) (r 6) fam m sc).
 - get m.
 - get arg.
 - get m.
 - get body.
 - get m.
 - exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))).
 - get la.
 - exact rm.
 - exact co.
 - get m.
 - exact dst.
Defined.
Definition origins G p old s d r P (F:frame G p old s d r P):derives G (ArithmeticStampCopyGuardedSource.origins (worker p s r d) (own p)).
Proof.
 destruct F as [m fam t prev D rm co sc dst L R la];pose proof (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))) as raw0.
 pose proof (and_left _ _ _ R) as arg;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ la))) as body.
 apply and_intro;apply and_intro;first [exact raw0|apply and_intro;[get m|apply and_intro;[get m|first [get body|get arg]]]].
Qed.
Definition limits G p old s d r P (F:frame G p old s d r P):derives G (ArithmeticGuardedContractumCeiling.limits (worker p s r d) (p 0) (ceiling p) (p 5) (ceiling p) (p 5)).
Proof. destruct F as [m fam t prev D rm co sc dst L R la];pose proof (and_left _ _ _ R) as arg;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ la))) as body;apply and_intro;[get m|apply and_intro;[get body|apply and_intro;[get m|get arg]]]. Qed.
Definition window G p old s d r P (F:frame G p old s d r P):derives G (ArithmeticUniformContractumRows.window p (worker p s r d)).
Proof. destruct F as [m fam t prev D rm co sc dst L R la];apply and_intro;[exact m|apply and_intro;[exact D|apply and_intro;[apply eq_reflexivity|apply and_intro;[apply reflexive|exact dst]]]]. Qed.
Definition align (s r:fs):=And (Eq (s 7) (r 14)) (Eq (s 10) (r 13)).
Theorem contractum G p old s d r P X (F:frame G p old s d r P) (A:derives G (align s r))
 (go:ArithmeticUniformContractumSupply.result G p (worker p s r d) (own p) X):derives G X.
Proof.
 eapply (ArithmeticUniformContractumSupply.fresh G p (worker p s r d) (own p) P (ceiling p) (p 5) (ceiling p) (p 5) X).
 - exact (ArithmeticRankedSweepBeta.lower G (base p s r) s P d (r 14) (r 13) (inputs G p old s d r P F) (and_left _ _ _ (prices G p old s d r P F)) A).
 - exact (origins G p old s d r P F).
 - exact (limits G p old s d r P F).
 - exact (window G p old s d r P F).
 - exact go.
Qed.
End ArithmeticUniformSweepBetaSource.
Print Assumptions ArithmeticUniformSweepBetaSource.contractum.
