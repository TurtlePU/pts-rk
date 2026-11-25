(** From an actual history of arbitrary contextual contractions to a
    literal ReadN certificate for its normal endpoint. All standardization
    witnesses share one elementary carrier independent of history length
    as a tower height. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFiniteSetActions ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticSuccessorDeductions ArithmeticGreedyStandardAdvance ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistoryStep ArithmeticGreedyStandardHistory ArithmeticStandardChainSyntax ArithmeticCommonStandardChain ArithmeticStandardBounds ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticConstructedStandardReadbackSyntax ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticGreedyStandardReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Local Abbreviation height:=ArithmeticStandardRecoveryCapacity.fixed_height.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition data (W V N n t l:term):=Add n (Add t (cap V l)).
Definition carrier W V N n t l:=Add V (Add N (Add W (Add (ArithmeticStandardBounds.limit W) (it height (data W V N n t l))))).
Definition slots (W V N R Q C Z n t u l L B A F H S X:term) i:=match i with
 |0=>B|1=>A|2=>F|3=>H|4=>S|5=>data W V N n t l|6=>V|7=>Q|8=>W|9=>R|10=>X|11=>l|12=>L|13=>n|14=>t|_=>u end.
Local Ltac sum_part:=first [apply reflexive|apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[|apply ArithmeticDigitBounds.extend_left];sum_part].
Definition with_tables G W V N R Q C n t u l L B A F H S X
 (Width:derives G (Le (carrier W V N n t l) B)) (M:derives G (model W R (Succ W))) (P:derives G (orig V R (Succ W) Q))
 (NM:derives G (ArithmeticNormalizedFacts.model N R (Succ W) C (Succ N)))
 (Scope0:derives G (fact R (Succ W) Scope [n;t])) (History:derives G (hist V Q n t u l L))
 (Normal:derives G (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [n;u]))
 (Models:derives G (ArithmeticStandardChainSyntax.common B A F H S)) (Big:derives G (orig B A (Succ B) X)):derives G (out B n t u).
Proof.
 pose (p:=slots W V N R Q C Zero n t u l L B A F H S X).
 assert (w:derives G (Le W B)) by (eapply transitive;[|exact Width];unfold carrier;sum_part).
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ Models) as mm.
 pose proof (ArithmeticModelCarrier.original_fact G W B R A Scope [n;t] w M mm Scope0) as sc.
 eapply (ArithmeticGreedyStandardHistory.readback G p).
 - constructor;[constructor;[exact Models|exact sc|unfold p,slots,data;sum_part|unfold p,slots,data;sum_part|eapply transitive;[|exact Width];unfold carrier,p,slots;sum_part]|exact M|exact P|exact Big|exact w|eapply transitive;[|exact Width];unfold carrier,p,slots;sum_part|unfold p,slots,data;sum_part|exact History].
 - exact Scope0.
 - eapply transitive;[|exact Width];unfold carrier;sum_part.
 - eapply (ArithmeticRelativeModelCarrier.normalized_fact G N B R (Succ W) A (Succ B) C F ArithmeticNormalizedProgram.Normal [n;u]);[eapply transitive;[|exact Width];unfold carrier;sum_part|apply ArithmeticSuccessorDeductions.successor_monotone;exact w|exact (ArithmeticModelCarrier.original_included _ _ _ _ _ w M mm)|exact NM|exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ Models)|exact Normal].
Defined.
Lemma carrier_rename W V N n t l f:rename_term f (carrier W V N n t l)=carrier (rename_term f W) (rename_term f V) (rename_term f N) (rename_term f n) (rename_term f t) (rename_term f l).
Proof. unfold carrier;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Local Ltac carried m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition choose_step G W V N R Q C n t u l L B A F H S
 (Width:derives G (Le (carrier W V N n t l) B)) (M:derives G (model W R (Succ W))) (P:derives G (orig V R (Succ W) Q))
 (NM:derives G (ArithmeticNormalizedFacts.model N R (Succ W) C (Succ N)))
 (Scope0:derives G (fact R (Succ W) Scope [n;t])) (History:derives G (hist V Q n t u l L))
 (Normal:derives G (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [n;u]))
 (Models:derives G (ArithmeticStandardChainSyntax.common B A F H S)):derives G (out B n t u).
Proof. eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G B A (Succ B))|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A0::?K) _=>assert (m:mv G (A0::K) Datatypes.S) by (intros x h;apply under,renaming;exact h) end.
 eapply (with_tables _ (shift_term W) (shift_term V) (shift_term N) (shift_term R) (shift_term Q) (shift_term C) (shift_term n) (shift_term t) (shift_term u) (shift_term l) (shift_term L) (shift_term B) (shift_term A) (shift_term F) (shift_term H) (shift_term S) (Var 0)).
 - pose proof (m _ Width) as h;cbn [rename_formula] in h;rewrite carrier_rename in h;exact h.
 - carried m M model_rename. - carried m P ArithmeticOriginalStepProgram.model_rename. - carried m NM ArithmeticNormalizedFacts.model_rename. - carried m Scope0 fact_rename. - carried m History ArithmeticNormalHistorySyntax.history_rename. - carried m Normal ArithmeticNormalizedFacts.fact_rename. - carried m Models ArithmeticStandardChainSyntax.common_rename. - eapply and_right;apply here.
Defined.
Theorem construct G W V N R Q C n t u l L
 (M:derives G (model W R (Succ W))) (P:derives G (orig V R (Succ W) Q))
 (NM:derives G (ArithmeticNormalizedFacts.model N R (Succ W) C (Succ N)))
 (Scope0:derives G (fact R (Succ W) Scope [n;t])) (History:derives G (hist V Q n t u l L))
 (Normal:derives G (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])):derives G (out (carrier W V N n t l) n t u).
Proof.
 pose (B:=carrier W V N n t l);pose proof (ArithmeticCommonStandardChain.construct G B) as H;unfold ArithmeticCommonStandardChain.package in H.
 eapply (eliminate 4 _);[|exact H];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (ArithmeticFiniteSetActions.capacity (Succ B)) G A) as m end.
 eapply (choose_step _ (up 4 W) (up 4 V) (up 4 N) (up 4 R) (up 4 Q) (up 4 C) (up 4 n) (up 4 t) (up 4 u) (up 4 l) (up 4 L) (up 4 B) (Var 3) (Var 2) (Var 1) (Var 0)).
 - unfold B,up;rewrite carrier_rename;apply reflexive.
 - carried m M model_rename. - carried m P ArithmeticOriginalStepProgram.model_rename. - carried m NM ArithmeticNormalizedFacts.model_rename. - carried m Scope0 fact_rename. - carried m History ArithmeticNormalHistorySyntax.history_rename. - carried m Normal ArithmeticNormalizedFacts.fact_rename. - apply here.
Qed.
End ArithmeticGreedyStandardReadback.
Print Assumptions ArithmeticGreedyStandardReadback.construct.
