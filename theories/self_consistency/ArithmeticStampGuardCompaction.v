(** Replay a guard and every ambient selection in fixed finite observers.
    Zero offset on the actual term provides the identity renaming. All
    destination capacities depend only on the rank carrier and raw scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetShiftBridge ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticGuardedStampProgram ArithmeticSelectedStampProgram ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticGuardedShiftStorage ArithmeticGuardedShift ArithmeticGuardedShiftSyntax ArithmeticSelectedUpper ArithmeticSelectedUpperSyntax ArithmeticStampCopyGuardedSource ArithmeticStampCopyLexicalWorkspace.
Module ArithmeticStampGuardCompaction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.model.
Local Abbreviation guard:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation origin:=ArithmeticStampCopyGuardedSource.origin.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Definition needed (V W:term) (i:nat):=match i with 0=>V|4=>limit W|_=>Zero end.
Definition size V W:=ArithmeticGuardedShiftStorage.capacity (needed V W).
Lemma size_ren V W f:rn f (size V W)=size (rn f V) (rn f W).
Proof. unfold size;change (rn f (ArithmeticGuardedShiftStorage.capacity (needed V W))) with (ArithmeticGuardedShiftStorage.capacity (fun i=>match i with 0=>rn f V|4=>rn f (limit W)|_=>Zero end));rewrite ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Definition slots V Z D m W R O Q H B S A T J (i:nat):=match i with 0=>V|1=>Z|2=>D|3=>m|4=>limit W|5=>R|6=>O|9=>size V W|10=>Q|11=>B|12=>S|13=>A|14=>T|15=>J|16=>H|_=>Zero end.
Definition old B S A T J:=And (raw A T (Succ A)) (And (ArithmeticSelectedStampProgram.model B T (Succ A) S) (ArithmeticGuardedStampProgram.model B S (Succ B) J)).
Definition setup G V Z D m W R O E Q H B S A T J (M:derives G (rank V D m Z))
 (C:derives G (cd (cfg (limit W) R O E))) (P:derives G (pair (limit W) R (size V W) Q H)) (N:derives G (old B S A T J)):
 ArithmeticGuardedShiftStorage.tables G (slots V Z D m W R O Q H B S A T J).
Proof. constructor;[exact M|exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ C)|eapply and_left;exact P|eapply and_left;eapply and_right;exact N|eapply and_left;exact N|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ C)|do 2 eapply and_right;exact N|eapply and_right;exact P|apply reflexive]. Defined.
Definition seed G B S A T J n t l (O:derives G (origin B S A T J n t l)):derives G (old B S A T J).
Proof. apply and_intro;[eapply and_left;exact O|apply and_intro;[eapply and_left;eapply and_right;exact O|eapply and_left;do 2 eapply and_right;exact O]]. Defined.
Theorem guarded G V Z D m W U R O E Q H B S A T J d n t l g h
 (M:derives G (rank V D m Z)) (RK:derives G (mark Z V d n t l g h))
 (WU:derives G (raw W U (Succ W))) (SC:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (C:derives G (cd (cfg (limit W) R O E))) (P:derives G (pair (limit W) R (size V W) Q H)) (OR:derives G (origin B S A T J n t l)):
 derives G (origin (size V W) Q (limit W) R H n t l).
Proof.
 pose (p:=slots V Z D m W R O Q H B S A T J);pose (T0:=setup G V Z D m W R O E Q H B S A T J M C P (seed _ _ _ _ _ _ _ _ _ OR)).
 pose proof (ArithmeticOffsetShiftBridge.zero_fact G (cfg (limit W) R O E) W U n Zero t C WU (reflexive _ _) (zero _ _) SC) as f.
 apply and_intro;[exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ C)|apply and_intro;[eapply and_left;exact P|apply and_intro;[eapply and_right;exact P|]]].
 pose proof (ArithmeticGuardedShift.prove G p d n t l g h Zero t M T0 RK (and_intro _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ OR))) f)) as k.
 eapply ArithmeticFactTransport.transport;[|exact k];repeat split;first [apply eq_reflexivity|apply arithmetic,addition_zero|exact tt].
Qed.
Theorem selected G V Z D m W U R O E Q H B S A T J d n t l g h i v
 (M:derives G (rank V D m Z)) (RK:derives G (mark Z V d n t l g h))
 (WU:derives G (raw W U (Succ W))) (SC:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (C:derives G (cd (cfg (limit W) R O E))) (P:derives G (pair (limit W) R (size V W) Q H)) (N:derives G (old B S A T J))
 (I:derives G (Le i n)) (BG:derives G (Le v V)) (S0:derives G (sel S B n i t l v)):derives G (sel Q (size V W) n i t l v).
Proof.
 pose (p:=slots V Z D m W R O Q H B S A T J);pose (T0:=setup G V Z D m W R O E Q H B S A T J M C P N);pose (q:=ArithmeticGuardedShiftStorage.grade p v).
 pose proof (ArithmeticOffsetShiftBridge.zero_fact G (cfg (limit W) R O E) W U n Zero t C WU (reflexive _ _) (zero _ _) SC) as f.
 pose proof (ArithmeticSelectedUpper.prove G q d n t l g h Zero i t M (ArithmeticGuardedShiftStorage.lower G p v T0 BG) RK (and_intro _ _ _ (zero _ i) (and_intro _ _ _ I (and_intro _ _ _ S0 f)))) as k.
 eapply ArithmeticFactTransport.transport;[|exact k];repeat split;first [apply eq_reflexivity|apply arithmetic,addition_zero|exact tt].
Qed.
End ArithmeticStampGuardCompaction.
Print Assumptions ArithmeticStampGuardCompaction.guarded.
Print Assumptions ArithmeticStampGuardCompaction.selected.
